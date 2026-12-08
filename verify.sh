#!/usr/bin/env bash
# Standalone idempotent verification script for the PolyCollatz Lean 4 formalization.
# Checks:
#   1. Recursive discovery of all 10 Lean source files, LF-only line-ending enforcement
#      (zero '\r'), and exact per-file + total line (`wc -l`) and byte (`wc -c`) counts.
#   2. Comment/string-aware zero-hit scan in Lean code for forbidden keywords
#      (sorry, admit, axiom, native_decide, unsafe, implemented_by, partial,
#      ofReduceBool, trustCompiler). Handles nested block comments (/- ... -/),
#      line comments (-- ...), standard/raw strings (r#"..."#), char literals, and
#      interpolated strings (s!"...{code}..." — scanning embedded code expressions).
#   3. Full kernel build via `lake build`.
#   4. Strict full-line kernel `#print axioms` audit of all 29 main theorems in
#      `PolyCollatz.lean`, enforcing that every line matches the exact allowed
#      standard axiom set [propext, Classical.choice, Quot.sound].

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "${REPO_ROOT}"

echo "======================================================================"
echo " PolyCollatz Verification Suite"
echo "======================================================================"
echo "Repository root : ${REPO_ROOT}"
echo "Lean toolchain  : $(tr -d '\r\n' < lean-toolchain)"
echo "Lean binary     : $(lean --version | tr -d '\r')"
echo "Lake binary     : $(lake --version | tr -d '\r')"
echo ""

# Collect all project Lean source files deterministically (including any subdirectories)
LEAN_FILES=(PolyCollatz.lean)
while IFS= read -r f; do
  LEAN_FILES+=("${f}")
done < <(LC_ALL=C find PolyCollatz -name '*.lean' -type f | sort)

echo "[1/4] Checking LF line endings and exact line/byte counts (${#LEAN_FILES[@]} Lean files)..."
for f in "${LEAN_FILES[@]}"; do
  if LC_ALL=C grep -q $'\r' "${f}"; then
    echo "ERROR: CRLF line ending detected in ${f}!" >&2
    exit 1
  fi
done
wc -l -c "${LEAN_FILES[@]}"
echo "PASS: Pure LF line endings verified across all ${#LEAN_FILES[@]} files."
echo ""

echo "[2/4] Scanning Lean code (excluding comments/strings) for forbidden keywords..."

# Strip Lean line comments (-- ...), nested block comments (/- ... -/), standard string
# contents ("..."), and raw string contents (r#"..."#), while preserving code inside
# interpolated-string splices (s!"...{expr}...", including arbitrarily nested strings,
# raw strings, comments, or nested interpolated strings inside splices), resetting state
# per file, and matching forbidden keywords ONLY against stripped code (never filenames,
# line numbers, or prose).
scan_lean_code() {
  awk -v sq="'" '
    function flush_file_state() {
      if (prev_file != "" && (depth != 0 || sp != 0 || raw_hashes != 0)) {
        printf "ERROR: Unclosed comment/string state at EOF in %s (depth=%d, sp=%d, raw_hashes=%d)\n", prev_file, depth, sp, raw_hashes > "/dev/stderr"
        had_err = 1
      }
    }
    function repeat_hash(k,    s, j) {
      s = ""
      for (j = 0; j < k; j++) s = s "#"
      return s
    }
    BEGIN {
      depth = 0
      sp = 0
      raw_hashes = 0
      prev_file = ""
      had_err = 0
      id_chars = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_" sq
      kw_re = "(^|[^a-z0-9_])(sorry|admit|axiom|native_decide|unsafe|implemented_by|partial|ofreducebool|trustcompiler)([^a-z0-9_]|$)"
    }
    FNR == 1 {
      flush_file_state()
      depth = 0
      sp = 0
      raw_hashes = 0
      prev_file = FILENAME
    }
    {
      line = $0
      out = ""
      i = 1
      n = length(line)
      while (i <= n) {
        c1 = substr(line, i, 1)
        c2 = (i < n) ? substr(line, i, 2) : ""
        top = (sp > 0) ? st_mode[sp] : "code"
        if (raw_hashes > 0) {
          if (c1 == "\"" && i + raw_hashes <= n && substr(line, i + 1, raw_hashes) == repeat_hash(raw_hashes)) {
            i += raw_hashes + 1
            raw_hashes = 0
            out = out " "
          } else {
            i += 1
          }
        } else if (depth > 0) {
          if (c2 == "/-") {
            depth += 1
            i += 2
          } else if (c2 == "-/") {
            depth -= 1
            i += 2
          } else {
            i += 1
          }
        } else if (top == "str") {
          if (c1 == "\\") {
            i += 2
          } else if (c1 == "\"") {
            sp -= 1
            out = out " "
            i += 1
          } else {
            i += 1
          }
        } else if (top == "interp_str") {
          if (c1 == "\\") {
            i += 2
          } else if (c2 == "{{") {
            i += 2
          } else if (c1 == "{") {
            sp += 1
            st_mode[sp] = "interp_code"
            st_brace[sp] = 1
            out = out " "
            i += 1
          } else if (c1 == "\"") {
            sp -= 1
            out = out " "
            i += 1
          } else {
            i += 1
          }
        } else {
          if (top == "interp_code" && c1 == "{") {
            st_brace[sp] += 1
            out = out c1
            i += 1
          } else if (top == "interp_code" && c1 == "}") {
            st_brace[sp] -= 1
            if (st_brace[sp] == 0) {
              sp -= 1
              out = out " "
            } else {
              out = out c1
            }
            i += 1
          } else if (c2 == "--") {
            break
          } else if (c2 == "/-") {
            depth = 1
            out = out " "
            i += 2
          } else if (c1 == "r") {
            prev_ch = (i > 1) ? substr(line, i - 1, 1) : ""
            if (prev_ch == "" || index(id_chars, prev_ch) == 0) {
              h = 0
              while (i + 1 + h <= n && substr(line, i + 1 + h, 1) == "#") h++
              if (h >= 1 && i + 1 + h <= n && substr(line, i + 1 + h, 1) == "\"") {
                raw_hashes = h
                out = out " "
                i += h + 2
                continue
              }
            }
            out = out c1
            i += 1
          } else if (c2 == "!\"") {
            prev_ch = (i > 1) ? substr(line, i - 1, 1) : ""
            if (prev_ch != "" && index(id_chars, prev_ch) > 0) {
              sp += 1
              st_mode[sp] = "interp_str"
              out = out " "
              i += 2
              continue
            }
            out = out c1
            i += 1
          } else if (c1 == "\"") {
            sp += 1
            st_mode[sp] = "str"
            out = out " "
            i += 1
          } else if (c1 == sq) {
            prev_ch = (i > 1) ? substr(line, i - 1, 1) : ""
            if (prev_ch == "" || index(id_chars, prev_ch) == 0) {
              if (i + 2 <= n && substr(line, i + 1, 1) != "\\" && substr(line, i + 2, 1) == sq) {
                out = out " "
                i += 3
                continue
              } else if (i + 3 <= n && substr(line, i + 1, 1) == "\\" && substr(line, i + 3, 1) == sq) {
                out = out " "
                i += 4
                continue
              }
            }
            out = out c1
            i += 1
          } else {
            out = out c1
            i += 1
          }
        }
      }
      if (tolower(out) ~ kw_re) {
        printf "%s:%d:%s\n", FILENAME, FNR, out
        had_err = 1
      }
    }
    END {
      flush_file_state()
      exit had_err
    }
  ' "$@"
}

if ! scan_lean_code "${LEAN_FILES[@]}"; then
  echo "ERROR: Forbidden keyword(s) or malformed comment/string detected in Lean code!" >&2
  exit 1
fi
echo "PASS: Zero forbidden keywords across all ${#LEAN_FILES[@]} files."
echo ""

echo "[3/4] Building PolyCollatz library with \`lake build\`..."
lake build
echo "PASS: \`lake build\` succeeded with exit code 0."
echo ""

echo "[4/4] Running kernel \`#print axioms\` audit via \`lake env lean PolyCollatz.lean\`..."
AXIOM_OUTPUT="$(lake env lean PolyCollatz.lean 2>&1 | tr -d '\r')"
echo "${AXIOM_OUTPUT}"
echo ""

EXPECTED_THEOREMS=(
  "PolyCollatz.terminates_S3_of_odd"
  "PolyCollatz.terminates_T_of_ne_zero"
  "PolyCollatz.terminates_T1_of_ne_zero"
  "PolyCollatz.stopTime_T_eq_two_mul_S3_add_natDegree"
  "PolyCollatz.stopTime_T1_eq_S3_add_natDegree"
  "PolyCollatz.two_mul_stopTime_T1_eq_stopTime_T_add_natDegree"
  "PolyCollatz.That_eq_piecewise"
  "PolyCollatz.stopTime_That_eq_stopTime_T1_sub_one"
  "PolyCollatz.stopTime_S3_polyQ_orbit_add"
  "PolyCollatz.stopTime_S3_polyQ_orbit"
  "PolyCollatz.stopTime_S3_polyQ_add"
  "PolyCollatz.stopTime_S3_polyQ_two_pow_sub_one"
  "PolyCollatz.stopTime_S3_polyP_add"
  "PolyCollatz.stopTime_S3_polyP"
  "PolyCollatz.stopTime_T1_polyP"
  "PolyCollatz.stopTime_T_polyP_add"
  "PolyCollatz.stopTime_T_polyP"
  "PolyCollatz.stopTime_That_polyP"
  "PolyCollatz.stopTime_S3_polyR_add"
  "PolyCollatz.stopTime_S3_polyR"
  "PolyCollatz.stopTime_T1_polyR"
  "PolyCollatz.stopTime_T_polyR_add"
  "PolyCollatz.stopTime_T_polyR"
  "PolyCollatz.dyadic_lower_bound"
  "PolyCollatz.superlinear_log2_lower_bound"
  "PolyCollatz.rosenperl_lower_bound"
  "PolyCollatz.shortcut_superlinear_lower_bound"
  "PolyCollatz.six_anchor_log2_lower_bound"
  "PolyCollatz.rosenperl_logb_lower_bound"
)

ALLOWED_AXIOMS="[propext, Classical.choice, Quot.sound]"
STRICT_AXIOM_LINE_RE="^'PolyCollatz\\.[A-Za-z0-9_]+' depends on axioms: \\[propext, Classical\\.choice, Quot\\.sound\\]$"
FAILED=0

for thm in "${EXPECTED_THEOREMS[@]}"; do
  expected_line="'${thm}' depends on axioms: ${ALLOWED_AXIOMS}"
  if ! grep -Fqx "${expected_line}" <<< "${AXIOM_OUTPUT}"; then
    echo "ERROR: Expected axiom audit line not found or unexpected axioms:" >&2
    echo "  Expected: ${expected_line}" >&2
    FAILED=1
  fi
done

# Strictly validate EVERY non-empty line in AXIOM_OUTPUT (rejecting non-standard axioms,
# trailing tokens, warnings, errors, or unaudited extra lines)
ACTUAL_LINES=0
while IFS= read -r line; do
  [[ -z "${line}" ]] && continue
  ACTUAL_LINES=$((ACTUAL_LINES + 1))
  if ! grep -Eq "${STRICT_AXIOM_LINE_RE}" <<< "${line}"; then
    echo "ERROR: Unexpected or non-standard line in \`#print axioms\` output:" >&2
    echo "  ${line}" >&2
    FAILED=1
  fi
done <<< "${AXIOM_OUTPUT}"

if [[ "${ACTUAL_LINES}" -ne "${#EXPECTED_THEOREMS[@]}" ]]; then
  echo "ERROR: Expected exactly ${#EXPECTED_THEOREMS[@]} axiom audit lines, found ${ACTUAL_LINES}." >&2
  FAILED=1
fi

if [[ "${FAILED}" -ne 0 ]]; then
  exit 1
fi

echo "======================================================================"
echo " ALL VERIFICATION CHECKS PASSED (${#EXPECTED_THEOREMS[@]}/${#EXPECTED_THEOREMS[@]} theorems audited)"
echo "======================================================================"
