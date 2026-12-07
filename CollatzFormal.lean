/-
Lean 4 formalization of the main statement of the paper
"The Collatz conjecture as an exponential Diophantine equation with a recursively defined exponent".

* `CollatzFormal/Defs.lean`     : the definitions used in the statements (Section 1.1 of the paper)
* `CollatzFormal/Basic.lean`    : Lemmas 2.1–2.4 and the spec/congruence lemmas
* `CollatzFormal/Main.lean`     : Theorems 3.1, 3.2 and the main Theorem 1.1 (`main_theorem`)
* `CollatzFormal/Faithful.lean` : `FCol` is exactly the rational number (1.1) of the paper, and the
                                  recurrence (1.2) only uses exact integer values
* `CollatzFormal/Check.lean`    : sanity checks (worked examples of the paper, axioms used)
-/
import CollatzFormal.Main
import CollatzFormal.Faithful
import CollatzFormal.Check
