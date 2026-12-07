/-
Lean 4 formalization of the main statement of the paper
"The Collatz conjecture as an exponential Diophantine equation with a recursively defined exponent".

This file contains only the DEFINITIONS that the main theorem talks about. They follow
Section 1.1 of the paper; the correspondence is:

* A parameter tuple `(p, s_1, …, s_n) ∈ P_n` is given by `n`, `p` and a function
  `s : ℕ → ℕ` with `s 0 = 0` (the paper's convention `s_0 := 0`); only `s 0, …, s n` matter.
  Then the prefix `(s_1, …, s_{k-1})` is simply `s` used with `k - 1` instead of `n`.
* `sumTerm s n`  =  Σ_{i=0}^{n-1} 3^i 2^{s_n - s_i}                         (numerator of (1.1))
* `Fh s n h`     =  (2^{s_n + 2h} - Σ_{i=0}^{n-1} 3^i 2^{s_n - s_i}) / 3^n  (the fraction (1.1))
* `qRule r t`    =  the case table of (1.2) for the residue `r` of F_Col(0, s_1..s_{k-1})
                    modulo 3 and `t = s_{k-1}`
* `q s k`        =  q_k  (q_1 = 2, q_k from (1.2) for k ≥ 2),   `qSum s n` = Σ_{i=2}^{n} q_i 3^{i-2}
* `hExp p s n`   =  h  =  q_1 + 3^{n-1} p + Σ_{i=2}^{n} q_i 3^{i-2}
* `FCol p s n`   =  F_Col(p, s_1, …, s_n)

`Fh` uses natural-number (floor) division. The file `Basic.lean` proves that for admissible
tuples the division is exact and the numerator is positive (`FCol_spec`, `FCol_rat`), so `FCol`
is exactly the rational number (1.1) of the paper, and `q_spec`/`hExp_spec` show that `q` and
`hExp` are exactly the recurrence (1.2) and the exponent of (1.1).
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Function.Iterate

namespace CollatzFormal

open Finset

/-! ### The Collatz map and the Collatz conjecture -/

/-- The Collatz map `Col(c) = c/2` for even `c` and `3c+1` for odd `c`. -/
def col (c : ℕ) : ℕ := if c % 2 = 0 then c / 2 else 3 * c + 1

/-- `c` reaches `1`: `Col^k(c) = 1` for some `k ∈ ℕ`. -/
def ReachesOne (c : ℕ) : Prop := ∃ k : ℕ, col^[k] c = 1

/-- The Collatz conjecture: every positive integer reaches `1`. -/
def CollatzConjecture : Prop := ∀ c : ℕ, 1 ≤ c → ReachesOne c

/-- `c` is a power of `2`. -/
def IsPowTwo (c : ℕ) : Prop := ∃ a : ℕ, c = 2 ^ a

/-! ### Parameter tuples and the Collatz function `F_Col` -/

/-- `(p, s_1, …, s_n) ∈ P_n`: `n ≥ 1`, `s_0 = 0`, `s_{i-1} < s_i` for `1 ≤ i < n` and
`s_{n-1} ≤ s_n` (the parameter `p ∈ ℕ` is unrestricted). -/
def Admissible (n : ℕ) (s : ℕ → ℕ) : Prop :=
  1 ≤ n ∧ s 0 = 0 ∧ (∀ i, i + 1 < n → s i < s (i + 1)) ∧ s (n - 1) ≤ s n

/-- The subtracted sum `Σ_{i=0}^{n-1} 3^i 2^{s_n - s_i}` in (1.1). -/
def sumTerm (s : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, 3 ^ i * 2 ^ (s n - s i)

/-- The fraction (1.1) for a given exponent `h`:
`(2^{s_n + 2h} - Σ_{i=0}^{n-1} 3^i 2^{s_n - s_i}) / 3^n`. -/
def Fh (s : ℕ → ℕ) (n h : ℕ) : ℕ := (2 ^ (s n + 2 * h) - sumTerm s n) / 3 ^ n

/-- The case table of (1.2): `r` is (a representative of) `F_Col(0, s_1, …, s_{k-1})` and
`t = s_{k-1}`. -/
def qRule (r t : ℕ) : ℕ :=
  if r % 3 = 1 then 0
  else if (r % 3 = 0 ∧ t % 2 = 0) ∨ (r % 3 = 2 ∧ t % 2 = 1) then 1
  else 2

/-- `qSum s k = Σ_{i=2}^{k} q_i 3^{i-2}`, computed together with the digits `q_i`:
`q_{k+2}` is `qRule` applied to `F_Col(0, s_1, …, s_{k+1}) = Fh s (k+1) (2 + qSum s (k+1))`. -/
def qSum (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k + 2 => qSum s (k + 1) + qRule (Fh s (k + 1) (2 + qSum s (k + 1))) (s (k + 1)) * 3 ^ k

/-- The values `q_k` of the recurrence (1.2) (`q_0` is unused). -/
def q (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | k + 2 => qRule (Fh s (k + 1) (2 + qSum s (k + 1))) (s (k + 1))

/-- The exponent `h = q_1 + 3^{n-1} p + Σ_{i=2}^{n} q_i 3^{i-2}`. -/
def hExp (p : ℕ) (s : ℕ → ℕ) (n : ℕ) : ℕ := q s 1 + 3 ^ (n - 1) * p + qSum s n

/-- The Collatz function `F_Col(p, s_1, …, s_n)` of (1.1). -/
def FCol (p : ℕ) (s : ℕ → ℕ) (n : ℕ) : ℕ := Fh s n (hExp p s n)

/-! ### The Diophantine Collatz conjecture (Conjecture 1.1) -/

/-- `(n, p, s_1, …, s_n)` solves the exponential Diophantine equation of Conjecture 1.1 for `c`:
`3^n c + Σ_{i=0}^{n-1} 3^i 2^{s_n - s_i} = 2^{s_n + 2(q_1 + 3^{n-1} p + Σ_{i=2}^{n} q_i 3^{i-2})}`. -/
def IsSolution (c n p : ℕ) (s : ℕ → ℕ) : Prop :=
  Admissible n s ∧
    3 ^ n * c + ∑ i ∈ range n, 3 ^ i * 2 ^ (s n - s i) = 2 ^ (s n + 2 * hExp p s n)

/-- Conjecture 1.1 (Diophantine Collatz conjecture): every positive integer `c` that is not a
power of `2` is a value of `F_Col`, i.e. the equation has a solution `(n, p, s_1, …, s_n)`. -/
def DiophantineCollatzConjecture : Prop :=
  ∀ c : ℕ, 1 ≤ c → ¬ IsPowTwo c → ∃ (n p : ℕ) (s : ℕ → ℕ), IsSolution c n p s

end CollatzFormal
