/-
Section 3 of the paper:
* Theorem 3.1 (totality and soundness): `theorem_3_1`,
* Theorem 3.2 (completeness and uniqueness): `theorem_3_2`,
* Theorem 1.1 (main result): `main_theorem` (and `main_theorem_FCol`).
-/
import CollatzFormal.Basic

namespace CollatzFormal

open Finset

/-! ### Small facts about the Collatz map and powers of two -/

theorem col_double (c : ℕ) : col (2 * c) = c := by
  unfold col
  rw [ite_eq_left (show 2 * c % 2 = 0 by omega)]
  omega

theorem col_odd {c : ℕ} (h : c % 2 = 1) : col c = 3 * c + 1 := by
  unfold col
  rw [ite_eq_right (show ¬ (c % 2 = 0) by omega)]

theorem col_iterate_pow_two : ∀ a : ℕ, col^[a] (2 ^ a) = 1
  | 0 => rfl
  | a + 1 => by
    rw [Function.iterate_succ_apply, pow_succ, mul_comm, col_double]
    exact col_iterate_pow_two a

theorem isPowTwo_of_double {c : ℕ} (h : IsPowTwo (2 * c)) : IsPowTwo c := by
  obtain ⟨a, ha⟩ := h
  cases a with
  | zero => rw [pow_zero] at ha; omega
  | succ a => exact ⟨a, by rw [pow_succ] at ha; omega⟩

theorem not_isPowTwo_of_odd {c : ℕ} (hodd : c % 2 = 1) (h1 : 1 < c) : ¬ IsPowTwo c := by
  rintro ⟨a, rfl⟩
  cases a with
  | zero => norm_num at h1
  | succ a => rw [pow_succ] at hodd; omega

/-! ### Admissible tuples -/

/-- `s` with the value at index `n` replaced by `v`. -/
def setAt (s : ℕ → ℕ) (n v : ℕ) : ℕ → ℕ := fun i => if i = n then v else s i

theorem setAt_self (s : ℕ → ℕ) (n v : ℕ) : setAt s n v n = v := by simp [setAt]

theorem setAt_ne {s : ℕ → ℕ} {n v i : ℕ} (h : i ≠ n) : setAt s n v i = s i := by
  simp [setAt, h]

theorem Admissible.mono {n : ℕ} {s : ℕ → ℕ} (hs : Admissible n s) : ∀ i ≤ n, s i ≤ s n := by
  obtain ⟨_, _, hinc, hlast⟩ := hs
  have key : ∀ d i, i + d ≤ n - 1 → s i ≤ s (i + d) := by
    intro d
    induction d with
    | zero => intro i _; simp
    | succ d ih =>
      intro i hi
      have h1 := ih i (by omega)
      have h2 := hinc (i + d) (by omega)
      rw [← add_assoc]
      omega
  intro i hi
  rcases Nat.lt_or_ge i n with h | h
  · have := key (n - 1 - i) i (by omega)
    rw [show i + (n - 1 - i) = n - 1 by omega] at this
    omega
  · exact le_of_eq (by rw [show i = n by omega])

theorem adm_dec {n : ℕ} {s : ℕ → ℕ} (hs : Admissible n s) (hlt : s (n - 1) < s n) :
    Admissible n (setAt s n (s n - 1)) := by
  obtain ⟨hn, h0, hinc, _⟩ := hs
  refine ⟨hn, ?_, fun i hi => ?_, ?_⟩
  · rw [setAt_ne (show 0 ≠ n by omega)]; exact h0
  · rw [setAt_ne (show i ≠ n by omega), setAt_ne (show i + 1 ≠ n by omega)]; exact hinc i hi
  · rw [setAt_ne (show n - 1 ≠ n by omega), setAt_self]; omega

theorem adm_inc {n : ℕ} {s : ℕ → ℕ} (hs : Admissible n s) :
    Admissible n (setAt s n (s n + 1)) := by
  obtain ⟨hn, h0, hinc, hlast⟩ := hs
  refine ⟨hn, ?_, fun i hi => ?_, ?_⟩
  · rw [setAt_ne (show 0 ≠ n by omega)]; exact h0
  · rw [setAt_ne (show i ≠ n by omega), setAt_ne (show i + 1 ≠ n by omega)]; exact hinc i hi
  · rw [setAt_ne (show n - 1 ≠ n by omega), setAt_self]; omega

theorem adm_pred {k : ℕ} {s : ℕ → ℕ} (hs : Admissible (k + 2) s) : Admissible (k + 1) s := by
  obtain ⟨_, h0, hinc, _⟩ := hs
  refine ⟨by omega, h0, fun i hi => hinc i (by omega), ?_⟩
  rw [show k + 1 - 1 = k by omega]
  exact (hinc k (by omega)).le

theorem adm_ext {m : ℕ} {s : ℕ → ℕ} (hs : Admissible (m + 1) s) (hlt : s m < s (m + 1)) :
    Admissible (m + 2) (setAt s (m + 2) (s (m + 1))) := by
  obtain ⟨_, h0, hinc, _⟩ := hs
  refine ⟨by omega, ?_, fun i hi => ?_, ?_⟩
  · rw [setAt_ne (show 0 ≠ m + 2 by omega)]; exact h0
  · rw [setAt_ne (show i ≠ m + 2 by omega), setAt_ne (show i + 1 ≠ m + 2 by omega)]
    rcases Nat.lt_or_ge (i + 1) (m + 1) with h | h
    · exact hinc i h
    · rw [show i = m by omega]; exact hlt
  · apply le_of_eq
    rw [show m + 2 - 1 = m + 1 by omega, setAt_ne (show m + 1 ≠ m + 2 by omega), setAt_self]

/-! ### Theorem 3.1 -/

/-- The conclusions of Theorem 3.1 for the value `c` of the tuple `(p, s_1, …, s_n)`. -/
structure SoundData (p : ℕ) (s : ℕ → ℕ) (n c : ℕ) : Prop where
  rep : Rep p s n c
  pos : 1 ≤ c
  parity : c % 2 = 0 ↔ s (n - 1) < s n
  orbit : col^[n + s n] c = 2 ^ (2 * hExp p s n)
  notPow : ∀ j < n + s n, ¬ IsPowTwo (col^[j] c)

/-- Theorem 3.1, by induction on `n + s_n` (for all `p` simultaneously). -/
theorem sound_aux (N : ℕ) : ∀ (n : ℕ) (s : ℕ → ℕ), Admissible n s → n + s n = N →
    ∀ p, ∃ c, SoundData p s n c := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n s hs hN p
  obtain ⟨hn1, hs0, hinc, hlast⟩ := id hs
  by_cases hlt : s (n - 1) < s n
  · -- Case `s_{n-1} < s_n`: `c = 2 c'`, `c'` the value of the tuple with `s_n - 1`.
    have hta : Admissible n (setAt s n (s n - 1)) := adm_dec hs hlt
    have htn : setAt s n (s n - 1) n = s n - 1 := setAt_self _ _ _
    obtain ⟨c', hc'⟩ := ih (n + (s n - 1)) (by omega) n (setAt s n (s n - 1)) hta
      (by rw [htn]) p
    have hagree : ∀ i < n, s i = setAt s n (s n - 1) i :=
      fun i hi => (setAt_ne (show i ≠ n by omega)).symm
    have hrep : Rep p s n (2 * c') :=
      rep_double (s := setAt s n (s n - 1)) (t := s) hagree (by rw [htn]; omega)
        (fun i hi => hta.mono i hi.le) hc'.rep
    have hh : hExp p (setAt s n (s n - 1)) n = hExp p s n :=
      hExp_congr (fun i hi => (hagree i hi).symm)
    have hsteps : n + s n = (n + setAt s n (s n - 1) n) + 1 := by rw [htn]; omega
    refine ⟨2 * c', hrep, by have := hc'.pos; omega, ⟨fun _ => hlt, fun _ => by omega⟩, ?_, ?_⟩
    · rw [hsteps, Function.iterate_succ_apply, col_double, hc'.orbit, hh]
    · intro j hj
      cases j with
      | zero => exact fun hp => hc'.notPow 0 (by omega) (isPowTwo_of_double hp)
      | succ j =>
        rw [Function.iterate_succ_apply, col_double]
        exact hc'.notPow j (by rw [htn]; omega)
  · have heq : s (n - 1) = s n := by omega
    rcases Nat.lt_or_ge 1 n with h2 | h1
    · -- Case `s_{n-1} = s_n`, `n ≥ 2`: `c = (c' - 1)/3`, `c'` the value of `(3p + q_n, s_1..s_{n-1})`.
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have heq' : s (k + 2) = s (k + 1) := by
        rw [show k + 2 - 1 = k + 1 by omega] at heq; exact heq.symm
      have ha1 : Admissible (k + 1) s := adm_pred hs
      obtain ⟨c0, hc0⟩ := ih (k + 1 + s (k + 1)) (by omega) (k + 1) s ha1 rfl 0
      obtain ⟨c', hc'⟩ := ih (k + 1 + s (k + 1)) (by omega) (k + 1) s ha1 rfl (3 * p + q s (k + 2))
      have hq : q s (k + 2) = qRule c0 (s (k + 1)) := by rw [q_spec, FCol_of_rep hc0.rep]
      have hmod3 : c' % 3 = 1 := by
        rw [period_three hc0.rep hc'.rep, ← hq]
        have := q_lt s k
        omega
      have heven : c' % 2 = 0 := by
        rw [hc'.parity, show k + 1 - 1 = k by omega]
        exact hinc k (by omega)
      have hne4 : c' ≠ 4 := fun h4 => hc'.notPow 0 (by omega) ⟨2, by norm_num [h4]⟩
      have hpos := hc'.pos
      obtain ⟨c, hc⟩ : ∃ c, c' = 3 * c + 1 := ⟨c' / 3, by omega⟩
      have hcodd : c % 2 = 1 := by omega
      have hc3 : 3 ≤ c := by omega
      have hrep : Rep p s (k + 2) c := (rep_odd_step heq').mpr (by rw [← hc]; exact hc'.rep)
      refine ⟨c, hrep, by omega, ⟨fun h => by omega, fun h => ?_⟩, ?_, ?_⟩
      · rw [show k + 2 - 1 = k + 1 by omega, heq'] at h
        omega
      · rw [show k + 2 + s (k + 2) = (k + 1 + s (k + 1)) + 1 by omega,
          Function.iterate_succ_apply, col_odd hcodd, ← hc, hc'.orbit, hExp_odd_step p s k]
      · intro j hj
        cases j with
        | zero => exact not_isPowTwo_of_odd (c := c) hcodd (by omega)
        | succ j =>
          rw [Function.iterate_succ_apply, col_odd hcodd, ← hc]
          exact hc'.notPow j (by omega)
    · -- Case `n = 1`, `s_1 = 0`: `c = (4^{p+2} - 1)/3`.
      have hn : n = 1 := by omega
      subst hn
      have hs1 : s 1 = 0 := by
        have h00 : s 0 = s 1 := heq
        omega
      obtain ⟨c, hc⟩ : ∃ c, 4 ^ (p + 2) = 3 * c + 1 :=
        ⟨4 ^ (p + 2) / 3, by have := four_pow_mod_three (p + 2); omega⟩
      have h16 : 16 ≤ 4 ^ (p + 2) := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ 4 ^ (p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4even : 4 ^ (p + 2) % 2 = 0 := by
        rw [pow_succ]; omega
      have hcodd : c % 2 = 1 := by omega
      refine ⟨c, (rep_one hs1).mpr hc.symm, by omega,
        ⟨fun h => by omega, fun h => ?_⟩, ?_, ?_⟩
      · have h' : s 0 < s 1 := h
        omega
      · rw [hs1, add_zero, Function.iterate_one, col_odd hcodd, ← hc, hExp_one, pow_mul]
        norm_num
      · intro j hj
        rw [hs1] at hj
        have hj0 : j = 0 := by omega
        subst hj0
        exact not_isPowTwo_of_odd (c := c) hcodd (by omega)

theorem sound {n : ℕ} {s : ℕ → ℕ} (hs : Admissible n s) (p : ℕ) : ∃ c, SoundData p s n c :=
  sound_aux _ n s hs rfl p

theorem soundData_of_rep {n p c : ℕ} {s : ℕ → ℕ} (hs : Admissible n s) (h : Rep p s n c) :
    SoundData p s n c := by
  obtain ⟨c', hc'⟩ := sound hs p
  rwa [rep_value_unique hc'.rep h] at hc'

/-- For admissible tuples, `FCol` is the exact value of the fraction (1.1). -/
theorem FCol_spec {n : ℕ} {s : ℕ → ℕ} (hs : Admissible n s) (p : ℕ) : Rep p s n (FCol p s n) := by
  obtain ⟨c, hc⟩ := sound hs p
  rw [FCol_of_rep hc.rep]
  exact hc.rep

theorem rep_iff_FCol {n p c : ℕ} {s : ℕ → ℕ} (hs : Admissible n s) :
    Rep p s n c ↔ FCol p s n = c :=
  ⟨FCol_of_rep, fun h => h ▸ FCol_spec hs p⟩

/-- **Theorem 3.1.** For every admissible tuple, `c = F_Col(p, s_1, …, s_n)` is a positive integer
(the fraction (1.1) is exact), `c` is even iff `s_{n-1} < s_n`, `Col^{n + s_n}(c) = 2^{2h}`, and no
earlier element of the orbit of `c` is a power of 2. In particular `c` reaches 1 and is not a power
of 2. -/
theorem theorem_3_1 {n : ℕ} {s : ℕ → ℕ} (hs : Admissible n s) (p : ℕ) :
    3 ^ n * FCol p s n + ∑ i ∈ range n, 3 ^ i * 2 ^ (s n - s i) = 2 ^ (s n + 2 * hExp p s n) ∧
    1 ≤ FCol p s n ∧
    (FCol p s n % 2 = 0 ↔ s (n - 1) < s n) ∧
    col^[n + s n] (FCol p s n) = 2 ^ (2 * hExp p s n) ∧
    (∀ j < n + s n, ¬ IsPowTwo (col^[j] (FCol p s n))) ∧
    ReachesOne (FCol p s n) ∧ ¬ IsPowTwo (FCol p s n) := by
  obtain ⟨c, hc⟩ := sound hs p
  rw [FCol_of_rep hc.rep]
  refine ⟨hc.rep, hc.pos, hc.parity, hc.orbit, hc.notPow, ⟨2 * hExp p s n + (n + s n), ?_⟩,
    hc.notPow 0 (by have := hs.1; omega)⟩
  rw [Function.iterate_add_apply, hc.orbit, col_iterate_pow_two]

/-! ### Theorem 3.2 -/

/-- Completeness, by induction on the number of steps to a power of 2. -/
theorem exists_rep : ∀ (t c : ℕ), IsPowTwo (col^[t] c) → 1 ≤ c → ¬ IsPowTwo c →
    ∃ (n p : ℕ) (s : ℕ → ℕ), Admissible n s ∧ Rep p s n c := by
  intro t
  induction t with
  | zero => intro c ht _ hnp; exact absurd ht hnp
  | succ t ih =>
    intro c ht hc1 hnp
    rw [Function.iterate_succ_apply] at ht
    rcases Nat.mod_two_eq_zero_or_one c with he | ho
    · -- `c` even: `c = 2 c'` with `Col(c) = c'`
      obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
      rw [col_double] at ht
      have hnp' : ¬ IsPowTwo c' := fun ⟨a, ha⟩ => hnp ⟨a + 1, by rw [ha]; ring⟩
      obtain ⟨n, p, s, hs, hrep⟩ := ih c' ht (by omega) hnp'
      refine ⟨n, p, setAt s n (s n + 1), adm_inc hs, ?_⟩
      exact rep_double (s := s) (t := setAt s n (s n + 1))
        (fun i hi => setAt_ne (show i ≠ n by omega)) (setAt_self _ _ _)
        (fun i hi => hs.mono i hi.le) hrep
    · -- `c` odd: `Col(c) = 3c + 1`
      rw [col_odd ho] at ht
      by_cases hp : IsPowTwo (3 * c + 1)
      · obtain ⟨a, ha⟩ := hp
        have hae : a % 2 = 0 := even_of_two_pow_mod_three (by omega)
        obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, by omega⟩
        have hc3 : 3 ≤ c := by
          by_contra hlt
          have hc1' : c = 1 := by omega
          exact hnp ⟨0, by simp [hc1']⟩
        have hb2 : 2 ≤ b := by
          by_contra hlt
          have hlt' : b < 2 := by omega
          interval_cases b <;> norm_num at ha <;> omega
        refine ⟨1, b - 2, fun _ => 0, ⟨le_rfl, rfl, fun i hi => by omega, le_rfl⟩, ?_⟩
        rw [rep_one (s := fun _ => 0) rfl, ha, show b - 2 + 2 = b by omega, pow_mul]
        norm_num
      · obtain ⟨n, p', s, hs, hrep⟩ := ih (3 * c + 1) ht (by omega) hp
        have hsd := soundData_of_rep hs hrep
        obtain ⟨c0, hc0⟩ := sound hs 0
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hs.1; omega⟩
        have hlt : s m < s (m + 1) := by
          have := hsd.parity.mp (by omega)
          rwa [show m + 1 - 1 = m by omega] at this
        have hq : q s (m + 2) = qRule c0 (s (m + 1)) := by rw [q_spec, FCol_of_rep hc0.rep]
        have hp3 : p' % 3 = q s (m + 2) := by
          rw [hq, ← period_three hc0.rep hrep]
          omega
        have hqq : q (setAt s (m + 2) (s (m + 1))) (m + 2) = q s (m + 2) :=
          q_congr (m + 2) (fun i hi => setAt_ne (show i ≠ m + 2 by omega))
        have h2 : setAt s (m + 2) (s (m + 1)) (m + 2) = setAt s (m + 2) (s (m + 1)) (m + 1) := by
          rw [setAt_self, setAt_ne (show m + 1 ≠ m + 2 by omega)]
        refine ⟨m + 2, p' / 3, setAt s (m + 2) (s (m + 1)), adm_ext hs hlt, ?_⟩
        rw [rep_odd_step h2, hqq,
          show 3 * (p' / 3) + q s (m + 2) = p' by have := q_lt s m; omega]
        exact (rep_congr (fun i hi => setAt_ne (show i ≠ m + 2 by omega))).mpr hrep

/-- Two representations of the same number need the same number of steps `n + s_n`. -/
theorem steps_eq {p p' n n' c : ℕ} {s s' : ℕ → ℕ} (h : SoundData p s n c)
    (h' : SoundData p' s' n' c) : n + s n = n' + s' n' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h'.notPow _ hlt ⟨_, h.orbit⟩
  · exact h.notPow _ hlt ⟨_, h'.orbit⟩

/-- Uniqueness, by induction on `n + s_n`. -/
theorem unique_aux (N : ℕ) : ∀ (c n p : ℕ) (s : ℕ → ℕ) (n' p' : ℕ) (s' : ℕ → ℕ),
    Admissible n s → Admissible n' s' → Rep p s n c → Rep p' s' n' c → n + s n = N →
    n = n' ∧ p = p' ∧ ∀ i ≤ n, s i = s' i := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c n p s n' p' s' hs hs' hr hr' hN
  have hd := soundData_of_rep hs hr
  have hd' := soundData_of_rep hs' hr'
  have hsteps := steps_eq hd hd'
  rcases Nat.mod_two_eq_zero_or_one c with he | ho
  · -- `c` even: both tuples end with a halving; remove it.
    have hlt := hd.parity.mp he
    have hlt' := hd'.parity.mp he
    have ht := adm_dec hs hlt
    have ht' := adm_dec hs' hlt'
    obtain ⟨d, hdd⟩ := sound ht p
    obtain ⟨d', hdd'⟩ := sound ht' p'
    have e1 : 2 * d = c := rep_value_unique
      (rep_double (s := setAt s n (s n - 1)) (t := s)
        (fun i hi => (setAt_ne (show i ≠ n by omega)).symm)
        (by rw [setAt_self]; omega) (fun i hi => ht.mono i hi.le) hdd.rep) hr
    have e2 : 2 * d' = c := rep_value_unique
      (rep_double (s := setAt s' n' (s' n' - 1)) (t := s')
        (fun i hi => (setAt_ne (show i ≠ n' by omega)).symm)
        (by rw [setAt_self]; omega) (fun i hi => ht'.mono i hi.le) hdd'.rep) hr'
    have hdd'' : Rep p' (setAt s' n' (s' n' - 1)) n' d := by
      rw [show d = d' by omega]; exact hdd'.rep
    obtain ⟨hn, hp, hsi⟩ := ih (n + (s n - 1)) (by omega) d n p (setAt s n (s n - 1)) n' p'
      (setAt s' n' (s' n' - 1)) ht ht' hdd.rep hdd'' (by rw [setAt_self])
    refine ⟨hn, hp, fun i hi => ?_⟩
    have h1 := hsi i hi
    rcases Nat.lt_or_ge i n with h | h
    · rwa [setAt_ne (show i ≠ n by omega), setAt_ne (show i ≠ n' by omega)] at h1
    · have hin : i = n := by omega
      rw [hin, setAt_self, ← hn, setAt_self] at h1
      rw [← hn] at hlt'
      rw [hin]
      omega
  · -- `c` odd: both tuples end with an inverse odd step.
    have heq : s (n - 1) = s n := by
      have h1 := hs.2.2.2
      have h2 : ¬ s (n - 1) < s n := fun h => by have := hd.parity.mpr h; omega
      omega
    have heq' : s' (n' - 1) = s' n' := by
      have h1 := hs'.2.2.2
      have h2 : ¬ s' (n' - 1) < s' n' := fun h => by have := hd'.parity.mpr h; omega
      omega
    rcases Nat.lt_or_ge 1 n with h2 | h1
    · rcases Nat.lt_or_ge 1 n' with h2' | h1'
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        obtain ⟨k', rfl⟩ : ∃ k', n' = k' + 2 := ⟨n' - 2, by omega⟩
        have e : s (k + 2) = s (k + 1) := by
          rw [show k + 2 - 1 = k + 1 by omega] at heq; exact heq.symm
        have e' : s' (k' + 2) = s' (k' + 1) := by
          rw [show k' + 2 - 1 = k' + 1 by omega] at heq'; exact heq'.symm
        obtain ⟨hk, hp3, hsi⟩ := ih (k + 1 + s (k + 1)) (by omega) (3 * c + 1) (k + 1)
          (3 * p + q s (k + 2)) s (k' + 1) (3 * p' + q s' (k' + 2)) s' (adm_pred hs)
          (adm_pred hs') ((rep_odd_step e).mp hr) ((rep_odd_step e').mp hr') rfl
        have hkk : k' = k := by omega
        rw [hkk] at hp3 e' ⊢
        have hq : q s (k + 2) = q s' (k + 2) := q_congr (k + 2) (fun i hi => hsi i (by omega))
        refine ⟨rfl, by omega, fun i hi => ?_⟩
        rcases Nat.lt_or_ge i (k + 2) with h | h
        · exact hsi i (by omega)
        · rw [show i = k + 2 by omega, e, e']
          exact hsi (k + 1) le_rfl
      · exfalso
        have hn' : n' = 1 := by have := hs'.1; omega
        subst hn'
        have h00 : s' 0 = s' 1 := heq'
        have := hs'.2.1
        omega
    · have hn : n = 1 := by have := hs.1; omega
      subst hn
      have hs1 : s 1 = 0 := by
        have h00 : s 0 = s 1 := heq
        have := hs.2.1
        omega
      have hn' : n' = 1 := by have := hs'.1; omega
      subst hn'
      have hs'1 : s' 1 = 0 := by omega
      have h4 : 4 ^ (p + 2) = 4 ^ (p' + 2) := by
        rw [← (rep_one hs1).mp hr, ← (rep_one hs'1).mp hr']
      have hpp : p + 2 = p' + 2 := Nat.pow_right_injective (by norm_num : 2 ≤ 4) h4
      refine ⟨rfl, by omega, fun i hi => ?_⟩
      interval_cases i
      · rw [hs.2.1, hs'.2.1]
      · rw [hs1, hs'1]

/-- **Theorem 3.2.** Every `c` that reaches 1 and is not a power of 2 equals
`F_Col(p, s_1, …, s_n)` for exactly one `n` and one admissible `(p, s_1, …, s_n)`. -/
theorem theorem_3_2 {c : ℕ} (hc : 1 ≤ c) (hreach : ReachesOne c) (hnp : ¬ IsPowTwo c) :
    (∃ (n p : ℕ) (s : ℕ → ℕ), Admissible n s ∧ FCol p s n = c) ∧
    ∀ (n p : ℕ) (s : ℕ → ℕ) (n' p' : ℕ) (s' : ℕ → ℕ),
      Admissible n s → FCol p s n = c → Admissible n' s' → FCol p' s' n' = c →
      n = n' ∧ p = p' ∧ ∀ i ≤ n, s i = s' i := by
  refine ⟨?_, fun n p s n' p' s' hs h hs' h' => ?_⟩
  · obtain ⟨k, hk⟩ := hreach
    obtain ⟨n, p, s, hs, hr⟩ := exists_rep k c ⟨0, by simpa using hk⟩ hc hnp
    exact ⟨n, p, s, hs, FCol_of_rep hr⟩
  · exact unique_aux _ c n p s n' p' s' hs hs' ((rep_iff_FCol hs).mpr h)
      ((rep_iff_FCol hs').mpr h') rfl

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1 (main result).** The Collatz conjecture is equivalent to the Diophantine Collatz
conjecture (Conjecture 1.1). Moreover, the values `n, p, s_1, …, s_n` in Conjecture 1.1, when they
exist, are unique. -/
theorem main_theorem :
    (CollatzConjecture ↔ DiophantineCollatzConjecture) ∧
    ∀ (c n p : ℕ) (s : ℕ → ℕ) (n' p' : ℕ) (s' : ℕ → ℕ),
      IsSolution c n p s → IsSolution c n' p' s' → n = n' ∧ p = p' ∧ ∀ i ≤ n, s i = s' i := by
  refine ⟨⟨fun hC c hc hnp => ?_, fun hD c hc => ?_⟩, fun c n p s n' p' s' h h' => ?_⟩
  · -- Collatz ⟹ Conjecture 1.1
    obtain ⟨k, hk⟩ := hC c hc
    obtain ⟨n, p, s, hs, hr⟩ := exists_rep k c ⟨0, by simpa using hk⟩ hc hnp
    exact ⟨n, p, s, hs, hr⟩
  · -- Conjecture 1.1 ⟹ Collatz
    by_cases hp : IsPowTwo c
    · obtain ⟨a, rfl⟩ := hp
      exact ⟨a, col_iterate_pow_two a⟩
    · obtain ⟨n, p, s, hs, hr⟩ := hD c hc hp
      have hd := soundData_of_rep hs hr
      exact ⟨2 * hExp p s n + (n + s n), by
        rw [Function.iterate_add_apply, hd.orbit, col_iterate_pow_two]⟩
  · -- uniqueness
    exact unique_aux _ c n p s n' p' s' h.1 h'.1 h.2 h'.2 rfl

/-- The equivalence part of Theorem 1.1, with `c = F_Col(p, s_1, …, s_n)` written with the function
`FCol` itself (uniqueness in this form is the second part of `theorem_3_2`). -/
theorem main_theorem_FCol :
    CollatzConjecture ↔
      ∀ c : ℕ, 1 ≤ c → ¬ IsPowTwo c → ∃ (n p : ℕ) (s : ℕ → ℕ), Admissible n s ∧ FCol p s n = c := by
  rw [main_theorem.1]
  refine ⟨fun hD c hc hnp => ?_, fun hF c hc hnp => ?_⟩
  · obtain ⟨n, p, s, hs, hr⟩ := hD c hc hnp
    exact ⟨n, p, s, hs, FCol_of_rep hr⟩
  · obtain ⟨n, p, s, hs, hf⟩ := hF c hc hnp
    exact ⟨n, p, s, hs, (rep_iff_FCol hs).mpr hf⟩

end CollatzFormal
