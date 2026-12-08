import PolyCollatz.Basic
import PolyCollatz.Truncation
import PolyCollatz.Duality
import PolyCollatz.LucasBlock
import PolyCollatz.BlockZero
import PolyCollatz.TailMonomial
import PolyCollatz.TailWindow
import PolyCollatz.ExactFormula
import PolyCollatz.LowerBound

/-!
# PolyCollatz: Root Module & Axiom Audit

Re-exports all theorems and audits the axioms of every main theorem via `#print axioms`.
-/

#print axioms PolyCollatz.terminates_S3_of_odd
#print axioms PolyCollatz.terminates_T_of_ne_zero
#print axioms PolyCollatz.terminates_T1_of_ne_zero
#print axioms PolyCollatz.stopTime_T_eq_two_mul_S3_add_natDegree
#print axioms PolyCollatz.stopTime_T1_eq_S3_add_natDegree
#print axioms PolyCollatz.two_mul_stopTime_T1_eq_stopTime_T_add_natDegree
#print axioms PolyCollatz.That_eq_piecewise
#print axioms PolyCollatz.stopTime_That_eq_stopTime_T1_sub_one
#print axioms PolyCollatz.stopTime_S3_polyQ_orbit_add
#print axioms PolyCollatz.stopTime_S3_polyQ_orbit
#print axioms PolyCollatz.stopTime_S3_polyQ_add
#print axioms PolyCollatz.stopTime_S3_polyQ_two_pow_sub_one
#print axioms PolyCollatz.stopTime_S3_polyP_add
#print axioms PolyCollatz.stopTime_S3_polyP
#print axioms PolyCollatz.stopTime_T1_polyP
#print axioms PolyCollatz.stopTime_T_polyP_add
#print axioms PolyCollatz.stopTime_T_polyP
#print axioms PolyCollatz.stopTime_That_polyP
#print axioms PolyCollatz.stopTime_S3_polyR_add
#print axioms PolyCollatz.stopTime_S3_polyR
#print axioms PolyCollatz.stopTime_T1_polyR
#print axioms PolyCollatz.stopTime_T_polyR_add
#print axioms PolyCollatz.stopTime_T_polyR
#print axioms PolyCollatz.dyadic_lower_bound
#print axioms PolyCollatz.superlinear_log2_lower_bound
#print axioms PolyCollatz.rosenperl_lower_bound
#print axioms PolyCollatz.shortcut_superlinear_lower_bound
#print axioms PolyCollatz.six_anchor_log2_lower_bound
#print axioms PolyCollatz.rosenperl_logb_lower_bound
