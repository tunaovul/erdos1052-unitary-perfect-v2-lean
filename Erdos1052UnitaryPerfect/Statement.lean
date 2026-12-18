import FormalConjectures.ErdosProblems.«1052»

/-!
# Unitary perfect numbers with `v₂(n) ≤ 6` (Erdős #1052, a variant): the statement

A unitary perfect number with at most six factors of 2 is one of `6, 60, 90, 87360`, and these
four are unitary perfect. Here `87360 = 2⁶·3·5·7·13`, so 6 is the smallest cutoff that reaches
the fourth known unitary perfect number.

Definitions: `Erdos1052.IsUnitaryPerfect` and `Erdos1052.properUnitaryDivisors` are imported
unchanged from google-deepmind/formal-conjectures, file `FormalConjectures/ErdosProblems/1052.lean`.
Their text is the same at the commit this project depends on,
`54914c8e4fcb429392af49d784274db329ae9feb`, and on `main` at
`b82068059201485513dab40429d151705e3ba299` (2026-12-17).

Shape: the same as formal-conjectures' `erdos_1052.variants.subbarao_warren` (added by commit
`c2c28eba3793231fe74fcd6c23f34ac262fe99eb`, cutoff `v₂ ≤ 2`, answer `{6, 60, 90}`,
Subbarao–Warren 1966), with the cutoff raised to 6. This statement is not in formal-conjectures.

Edge cases: `n = 0` is not unitary perfect (`0 < n` is part of the definition), so the
equivalence holds there. Odd `n` have `v₂ = 0 ≤ 6`, so the statement includes "there is no odd
unitary perfect number". The versions with cutoffs 2 to 5 (answer `{6, 60, 90}`) follow at once.
-/

namespace Erdos1052UnitaryPerfect

open _root_.Erdos1052

/-- The unitary perfect numbers `n` with `v₂(n) ≤ 6` are exactly `6, 60, 90, 87360`. -/
def statement : Prop :=
  ∀ n : ℕ, (IsUnitaryPerfect n ∧ n.factorization 2 ≤ 6) ↔ n ∈ ({6, 60, 90, 87360} : Set ℕ)

end Erdos1052UnitaryPerfect
