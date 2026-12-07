/-
Sanity checks: the worked examples of Section 1.1 of the paper are computed
by the definitions, and the main results depend only on the standard axioms.
-/
import CollatzFormal.Faithful

namespace CollatzFormal

/-- The tuple `(s_1, s_2, s_3) = (1, 2, 2)` of the example in Section 1.1 (with `s_0 = 0`). -/
def sEx : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | _ => 2

/-- `q_2 = 0` (from `F_Col(0, 1) = 10 ≡ 1`) and `q_3 = 1` (from `F_Col(0, 1, 2) = 6 ≡ 0`, `s_2` even). -/
example : FCol 0 sEx 1 = 10 ∧ FCol 0 sEx 2 = 6 ∧ q sEx 2 = 0 ∧ q sEx 3 = 1 ∧ hExp 0 sEx 3 = 5 := by
  decide

/-- `F_Col(0, 1, 2, 2) = (2^{12} - 2^2 - 3·2 - 9)/27 = 151`. -/
example : FCol 0 sEx 3 = 151 := by decide

/-- `F_Col(p, 0) = (4^{p+2} - 1)/3` gives `5, 21, 85`. -/
example : FCol 0 (fun _ => 0) 1 = 5 ∧ FCol 1 (fun _ => 0) 1 = 21 ∧ FCol 2 (fun _ => 0) 1 = 85 := by
  decide

/-- `151 → 454 → 227 → 682 → 341 → 1024 = 2^{2·5}` (Theorem 3.1(b) for this tuple). -/
example : col^[5] 151 = 2 ^ (2 * 5) := by decide

end CollatzFormal

#print axioms CollatzFormal.main_theorem
#print axioms CollatzFormal.main_theorem_FCol
#print axioms CollatzFormal.theorem_3_1
#print axioms CollatzFormal.theorem_3_2
#print axioms CollatzFormal.FCol_rat
#print axioms CollatzFormal.q_uses_exact_value
