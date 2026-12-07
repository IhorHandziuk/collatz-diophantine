/-
Lemmas of Section 2 of the paper:
* Lemma 2.1 (`two_pow_mod_three`, `even_of_two_pow_mod_three`),
* Lemma 2.3 (`four_pow_three_pow`, `four_pow_mul`),
* Lemma 2.2, the recursion identities of the modified Collatz graph
  (`rep_one`, `rep_double`, `rep_odd_step`),
* Lemma 2.4, the period-3 lemma (`period_three`),
together with the facts that the definitions of `Defs.lean` are exactly the formulas of the paper
(`q_spec`, `qSum_eq`, `hExp_spec`) and that they only depend on `s 0, …, s n` (`*_congr`).

Everything is stated for the "equation form" `Rep p s n c` of `c = F_Col(p, s_1, …, s_n)`.
-/
import CollatzFormal.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
import Mathlib.Tactic.IntervalCases

namespace CollatzFormal

open Finset

/-- The equation form of `c = F_Col(p, s_1, …, s_n)`:
`3^n c + Σ_{i<n} 3^i 2^{s_n - s_i} = 2^{s_n + 2h}`. -/
def Rep (p : ℕ) (s : ℕ → ℕ) (n c : ℕ) : Prop :=
  3 ^ n * c + sumTerm s n = 2 ^ (s n + 2 * hExp p s n)

theorem isSolution_iff_rep {c n p : ℕ} {s : ℕ → ℕ} :
    IsSolution c n p s ↔ Admissible n s ∧ Rep p s n c := Iff.rfl

/-- A tuple determines its value. -/
theorem rep_value_unique {p n c c' : ℕ} {s : ℕ → ℕ} (h : Rep p s n c) (h' : Rep p s n c') :
    c = c' := by
  unfold Rep at h h'
  have : 3 ^ n * c = 3 ^ n * c' := by omega
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : (0 : ℕ) < 3) n) this

/-- If the equation holds, the floor division in `FCol` is exact. -/
theorem FCol_of_rep {p n c : ℕ} {s : ℕ → ℕ} (h : Rep p s n c) : FCol p s n = c := by
  unfold FCol Fh
  unfold Rep at h
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (pow_pos (by norm_num : (0 : ℕ) < 3) n)]

/-! ### Lemma 2.1 and Lemma 2.3 -/

theorem two_pow_mod_three : ∀ k : ℕ, 2 ^ k % 3 = if k % 2 = 0 then 1 else 2
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
    have ih := two_pow_mod_three k
    have h : 2 ^ (k + 2) = 2 ^ k * 4 := by ring
    have hk : (k + 2) % 2 = k % 2 := by omega
    rw [h, Nat.mul_mod, ih, hk]
    split_ifs <;> norm_num

/-- Lemma 2.1: if `2^a ≡ 1 (mod 3)` then `a` is even. -/
theorem even_of_two_pow_mod_three {a : ℕ} (h : 2 ^ a % 3 = 1) : a % 2 = 0 := by
  rw [two_pow_mod_three] at h
  split_ifs at h with ha
  · exact ha
  · omega

theorem four_pow_mod_three (k : ℕ) : 4 ^ k % 3 = 1 := by
  rw [Nat.pow_mod]; norm_num

/-- Lemma 2.3 (sharp form): `4^{3^m} = 1 + 3^{m+1} l` with `l ≡ 1 (mod 3)`. -/
theorem four_pow_three_pow (m : ℕ) : ∃ k, 4 ^ 3 ^ m = 1 + 3 ^ (m + 1) + 3 ^ (m + 2) * k := by
  induction m with
  | zero => exact ⟨0, by norm_num⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 3 ^ m * (1 + 3 * k) ^ 2 + (3 ^ m) ^ 2 * (1 + 3 * k) ^ 3, ?_⟩
    rw [pow_succ 3 m, pow_mul 4 (3 ^ m) 3, hk]
    ring

/-- Lemma 2.3, second part: `(4^{3^m x} - 1) / 3^{m+1} ≡ x (mod 3)`. -/
theorem four_pow_mul (m x : ℕ) : ∃ K, 4 ^ (3 ^ m * x) = 1 + 3 ^ (m + 1) * x + 3 ^ (m + 2) * K := by
  obtain ⟨k, hk⟩ := four_pow_three_pow m
  induction x with
  | zero => exact ⟨0, by simp⟩
  | succ x ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨k + K + 3 ^ m * x + 3 ^ (m + 1) * (x * k + K) + 3 ^ (m + 2) * K * k, ?_⟩
    rw [mul_add_one (3 ^ m) x, pow_add 4 (3 ^ m * x) (3 ^ m), hK, hk]
    ring

/-! ### The definitions are those of the paper -/

theorem qSum_succ_succ (s : ℕ → ℕ) (k : ℕ) :
    qSum s (k + 2) = qSum s (k + 1) + q s (k + 2) * 3 ^ k := rfl

theorem qRule_lt (r t : ℕ) : qRule r t < 3 := by
  unfold qRule; split_ifs <;> norm_num

theorem q_lt (s : ℕ → ℕ) (k : ℕ) : q s (k + 2) < 3 := qRule_lt _ _

/-- The recurrence (1.2): `q_k = qRule (F_Col(0, s_1, …, s_{k-1})) s_{k-1}` for `k ≥ 2`. -/
theorem q_spec (s : ℕ → ℕ) (k : ℕ) : q s (k + 2) = qRule (FCol 0 s (k + 1)) (s (k + 1)) := by
  simp [q, FCol, hExp]

theorem q_one (s : ℕ → ℕ) : q s 1 = 2 := rfl

theorem qSum_eq (s : ℕ → ℕ) : ∀ n, qSum s n = ∑ i ∈ Icc 2 n, q s i * 3 ^ (i - 2)
  | 0 => by
    rw [Finset.Icc_eq_empty (show ¬ (2 ≤ 0) by norm_num), Finset.sum_empty]
    rfl
  | 1 => by
    rw [Finset.Icc_eq_empty (show ¬ (2 ≤ 1) by norm_num), Finset.sum_empty]
    rfl
  | k + 2 => by
    rw [qSum_succ_succ, qSum_eq s (k + 1), Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1 + 1)]
    simp

/-- The exponent of (1.1): `h = q_1 + 3^{n-1} p + Σ_{i=2}^{n} q_i 3^{i-2}`. -/
theorem hExp_spec (p : ℕ) (s : ℕ → ℕ) (n : ℕ) :
    hExp p s n = q s 1 + 3 ^ (n - 1) * p + ∑ i ∈ Icc 2 n, q s i * 3 ^ (i - 2) := by
  rw [hExp, qSum_eq]

/-! ### Only `s 0, …, s n` matter -/

theorem sumTerm_congr {n : ℕ} {s t : ℕ → ℕ} (h : ∀ i ≤ n, s i = t i) :
    sumTerm s n = sumTerm t n := by
  unfold sumTerm
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [h i (Finset.mem_range.mp hi).le, h n le_rfl]

theorem Fh_congr {n hh : ℕ} {s t : ℕ → ℕ} (h : ∀ i ≤ n, s i = t i) : Fh s n hh = Fh t n hh := by
  unfold Fh
  rw [sumTerm_congr h, h n le_rfl]

theorem qSum_congr {s t : ℕ → ℕ} : ∀ n, (∀ i < n, s i = t i) → qSum s n = qSum t n
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, h => by
    rw [qSum_succ_succ, qSum_succ_succ, qSum_congr (k + 1) (fun i hi => h i (by omega))]
    simp only [q]
    rw [qSum_congr (k + 1) (fun i hi => h i (by omega)),
      Fh_congr (n := k + 1) (fun i hi => h i (by omega)), h (k + 1) (by omega)]

theorem q_congr {s t : ℕ → ℕ} : ∀ k, (∀ i < k, s i = t i) → q s k = q t k
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, h => by
    simp only [q]
    rw [qSum_congr (k + 1) (fun i hi => h i (by omega)),
      Fh_congr (n := k + 1) (fun i hi => h i (by omega)), h (k + 1) (by omega)]

theorem hExp_congr {p n : ℕ} {s t : ℕ → ℕ} (h : ∀ i < n, s i = t i) :
    hExp p s n = hExp p t n := by
  unfold hExp
  rw [qSum_congr n h, q_one, q_one]

theorem rep_congr {p n c : ℕ} {s t : ℕ → ℕ} (h : ∀ i ≤ n, s i = t i) :
    Rep p s n c ↔ Rep p t n c := by
  unfold Rep
  rw [sumTerm_congr h, hExp_congr (fun i hi => h i hi.le), h n le_rfl]

/-! ### Lemma 2.2: the recursion identities -/

/-- With `s_1 = 0` the subtracted sum is `3^0 2^{s_1 - s_0} = 1`. -/
theorem sumTerm_one {s : ℕ → ℕ} (h1 : s 1 = 0) : sumTerm s 1 = 1 := by
  simp [sumTerm, h1]

theorem hExp_one (p : ℕ) (s : ℕ → ℕ) : hExp p s 1 = p + 2 := by
  norm_num [hExp, q, qSum]
  omega

/-- Lemma 2.2(a): `F_Col(p, 0) = (4^{p+2} - 1)/3`. -/
theorem rep_one {p c : ℕ} {s : ℕ → ℕ} (h1 : s 1 = 0) :
    Rep p s 1 c ↔ 3 * c + 1 = 4 ^ (p + 2) := by
  unfold Rep
  rw [sumTerm_one h1, hExp_one, h1, pow_one, zero_add, pow_mul]
  norm_num

/-- Lemma 2.2(b): increasing `s_n` by one doubles the value. -/
theorem rep_double {p n c : ℕ} {s t : ℕ → ℕ} (hlt : ∀ i < n, t i = s i) (hn : t n = s n + 1)
    (hmono : ∀ i < n, s i ≤ s n) (h : Rep p s n c) : Rep p t n (2 * c) := by
  unfold Rep at *
  have hsum : sumTerm t n = 2 * sumTerm s n := by
    unfold sumTerm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have hle := hmono i hi
    rw [hlt i hi, hn, show s n + 1 - s i = (s n - s i) + 1 by omega, pow_succ]
    ring
  have hh : hExp p t n = hExp p s n := hExp_congr (fun i hi => hlt i hi)
  rw [hsum, hh, hn]
  calc 3 ^ n * (2 * c) + 2 * sumTerm s n = 2 * (3 ^ n * c + sumTerm s n) := by ring
    _ = 2 * 2 ^ (s n + 2 * hExp p s n) := by rw [h]
    _ = 2 ^ (s n + 1 + 2 * hExp p s n) := by ring

theorem sumTerm_odd_step (s : ℕ → ℕ) (k : ℕ) (hs : s (k + 2) = s (k + 1)) :
    sumTerm s (k + 2) = sumTerm s (k + 1) + 3 ^ (k + 1) := by
  unfold sumTerm
  rw [Finset.sum_range_succ _ (k + 1), hs, Nat.sub_self, pow_zero, mul_one]

theorem hExp_odd_step (p : ℕ) (s : ℕ → ℕ) (k : ℕ) :
    hExp p s (k + 2) = hExp (3 * p + q s (k + 2)) s (k + 1) := by
  unfold hExp
  rw [qSum_succ_succ, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
  ring

/-- Lemma 2.2(c): appending `s_{n+1} = s_n` is the inverse odd step `x ↦ (x-1)/3` applied to the
node `F_Col(3p + q_{n+1}, s_1, …, s_n)`. -/
theorem rep_odd_step {p c k : ℕ} {s : ℕ → ℕ} (hs : s (k + 2) = s (k + 1)) :
    Rep p s (k + 2) c ↔ Rep (3 * p + q s (k + 2)) s (k + 1) (3 * c + 1) := by
  unfold Rep
  rw [sumTerm_odd_step s k hs, hExp_odd_step p s k, hs]
  have : 3 ^ (k + 2) * c + (sumTerm s (k + 1) + 3 ^ (k + 1)) =
      3 ^ (k + 1) * (3 * c + 1) + sumTerm s (k + 1) := by ring
  rw [this]

/-! ### Lemma 2.4 (period 3) -/

/-- `F(x, s) = F(0, s) + 2^{s_n + 2 h_0} (x + 3K)` for some `K`. -/
theorem rep_shift {m x c0 cx : ℕ} {s : ℕ → ℕ} (h0 : Rep 0 s (m + 1) c0) (hx : Rep x s (m + 1) cx) :
    ∃ K, cx = c0 + 2 ^ (s (m + 1) + 2 * hExp 0 s (m + 1)) * x +
      3 * (2 ^ (s (m + 1) + 2 * hExp 0 s (m + 1)) * K) := by
  obtain ⟨K, hK⟩ := four_pow_mul m x
  refine ⟨K, ?_⟩
  unfold Rep at h0 hx
  have hexp : s (m + 1) + 2 * hExp x s (m + 1) =
      (s (m + 1) + 2 * hExp 0 s (m + 1)) + 2 * (3 ^ m * x) := by
    unfold hExp
    rw [Nat.add_sub_cancel]
    ring
  rw [hexp, pow_add 2 (s (m + 1) + 2 * hExp 0 s (m + 1)) (2 * (3 ^ m * x)),
    pow_mul 2 2 (3 ^ m * x), show (2 : ℕ) ^ 2 = 4 by norm_num, hK] at hx
  have h3 : (3 : ℕ) ^ (m + 2) = 3 * 3 ^ (m + 1) := by ring
  rw [h3] at hx
  have hA : 0 < 3 ^ (m + 1) := pow_pos (by norm_num : (0 : ℕ) < 3) (m + 1)
  generalize 2 ^ (s (m + 1) + 2 * hExp 0 s (m + 1)) = E at h0 hx ⊢
  generalize sumTerm s (m + 1) = S at h0 hx
  generalize 3 ^ (m + 1) = A at h0 hx hA
  apply Nat.eq_of_mul_eq_mul_left hA
  zify at h0 hx ⊢
  linear_combination hx - h0

/-- Lemma 2.4: the residue of `F_Col(x, s_1, …, s_n)` modulo 3 is `1` exactly when
`x ≡ q_{n+1} (mod 3)`, where `q_{n+1}` is given by (1.2). -/
theorem period_three {m x c0 cx : ℕ} {s : ℕ → ℕ} (h0 : Rep 0 s (m + 1) c0)
    (hx : Rep x s (m + 1) cx) : cx % 3 = 1 ↔ x % 3 = qRule c0 (s (m + 1)) := by
  obtain ⟨K, hK⟩ := rep_shift h0 hx
  have h2 := two_pow_mod_three (s (m + 1) + 2 * hExp 0 s (m + 1))
  have hpar : (s (m + 1) + 2 * hExp 0 s (m + 1)) % 2 = s (m + 1) % 2 := by omega
  rw [hpar] at h2
  have hmul := Nat.mul_mod (2 ^ (s (m + 1) + 2 * hExp 0 s (m + 1))) x 3
  rw [h2] at hmul
  generalize 2 ^ (s (m + 1) + 2 * hExp 0 s (m + 1)) * x = T at hK hmul
  generalize 2 ^ (s (m + 1) + 2 * hExp 0 s (m + 1)) * K = U at hK
  unfold qRule
  split_ifs at hmul ⊢ <;> constructor <;> intro h <;> omega

end CollatzFormal
