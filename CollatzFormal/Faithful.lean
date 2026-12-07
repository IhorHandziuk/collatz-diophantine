/-
Faithfulness of the formal statement: the objects of `Defs.lean` are exactly
those of Section 1.1 of the paper.

* `FCol_rat`: for every admissible tuple, `FCol p s n` (defined with natural-number division) is
  equal to the rational number (1.1) of the paper; in particular (1.1) is a positive integer.
* `Admissible.prefix`: the prefixes `(0, s_1, …, s_{k-1})` used in the recurrence (1.2) are
  admissible, so by `FCol_rat` the residues in (1.2) are residues of genuine integers.
* `q_spec'`, `hExp_spec`: `q` and `hExp` are the recurrence (1.2) and the exponent of (1.1).
-/
import CollatzFormal.Main
import Mathlib.Algebra.Field.Rat

namespace CollatzFormal

open Finset

/-- `F_Col(p, s_1, …, s_n)` is the rational number (1.1), and it is a positive integer. -/
theorem FCol_rat {n : ℕ} {s : ℕ → ℕ} (hs : Admissible n s) (p : ℕ) :
    (FCol p s n : ℚ) =
      ((2 : ℚ) ^ (s n + 2 * hExp p s n) - ∑ i ∈ range n, (3 : ℚ) ^ i * 2 ^ (s n - s i)) / 3 ^ n ∧
    1 ≤ FCol p s n := by
  refine ⟨?_, (theorem_3_1 hs p).2.1⟩
  have h := FCol_spec hs p
  unfold Rep sumTerm at h
  have h' : ((3 ^ n * FCol p s n + ∑ i ∈ range n, 3 ^ i * 2 ^ (s n - s i) : ℕ) : ℚ) =
      ((2 ^ (s n + 2 * hExp p s n) : ℕ) : ℚ) := by rw [h]
  push_cast at h'
  rw [eq_div_iff (pow_ne_zero n (by norm_num : (3 : ℚ) ≠ 0))]
  linarith

/-- Prefixes of admissible tuples are admissible. -/
theorem Admissible.prefix {n k : ℕ} {s : ℕ → ℕ} (hs : Admissible n s) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) : Admissible k s := by
  rcases Nat.eq_or_lt_of_le hkn with h | h
  · rw [h]; exact hs
  · obtain ⟨_, h0, hinc, _⟩ := hs
    have hlast := hinc (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hlast
    exact ⟨hk1, h0, fun i hi => hinc i (by omega), hlast.le⟩

/-- The recurrence (1.2) for every `k ≥ 2`: `q_k = qRule (F_Col(0, s_1, …, s_{k-1})) s_{k-1}`. -/
theorem q_spec' (s : ℕ → ℕ) {k : ℕ} (hk : 2 ≤ k) :
    q s k = qRule (FCol 0 s (k - 1)) (s (k - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [q_spec, show j + 2 - 1 = j + 1 by omega]

/-- For an admissible tuple and `2 ≤ k ≤ n`, the value `F_Col(0, s_1, …, s_{k-1})` used for `q_k`
is the exact (positive integer) value of the fraction (1.1) for the prefix. -/
theorem q_uses_exact_value {n k : ℕ} {s : ℕ → ℕ} (hs : Admissible n s) (hk : 2 ≤ k) (hkn : k ≤ n) :
    q s k = qRule (FCol 0 s (k - 1)) (s (k - 1)) ∧
    (FCol 0 s (k - 1) : ℚ) = ((2 : ℚ) ^ (s (k - 1) + 2 * hExp 0 s (k - 1)) -
      ∑ i ∈ range (k - 1), (3 : ℚ) ^ i * 2 ^ (s (k - 1) - s i)) / 3 ^ (k - 1) :=
  ⟨q_spec' s hk, (FCol_rat (hs.prefix (by omega) (by omega)) 0).1⟩

end CollatzFormal
