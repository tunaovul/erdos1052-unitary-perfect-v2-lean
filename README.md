# Unitary perfect numbers with $v_2(n) \le 6$ (Erdős #1052, a variant) in Lean 4

[![Lean Action CI](https://github.com/tunaovul/erdos1052-unitary-perfect-v2-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/tunaovul/erdos1052-unitary-perfect-v2-lean/actions/workflows/lean_action_ci.yml)

A divisor $d$ of $n$ is *unitary* if $\gcd(d, n/d) = 1$, and $n > 0$ is *unitary perfect* if it
is the sum of its unitary divisors other than $n$ itself. This repository contains a complete
Lean 4 / Mathlib proof that

> a unitary perfect number $n$ with $v_2(n) \le 6$ is one of $6, 60, 90, 87360$,

and that these four are unitary perfect. Here $v_2(n)$ is the exponent of 2 in $n$, and
$87360 = 2^6 \cdot 3 \cdot 5 \cdot 7 \cdot 13$, so 6 is the smallest cutoff that reaches the
fourth known unitary perfect number. The definitions are formal-conjectures' own, imported
unchanged. As far as we know, this is the first Lean proof for cutoff 6: a search on 2026-12-17
(formal-conjectures `main` and its open pull requests, the Palomar registry, plby/lean-proofs,
Left to Solve, and GitHub code and repository search) found Lean proofs only up to cutoff 2.

The mathematics is known (see [Background](#background)); no new mathematics is claimed.

[Erdős problem #1052](https://www.erdosproblems.com/1052) asks whether there are only finitely
many unitary perfect numbers. Five are known: $6, 60, 90, 87360$ and
$146361946186458562560000 = 2^{18} \cdot 3 \cdot 5^4 \cdot 7 \cdot 11 \cdot 13 \cdot 19 \cdot 37
\cdot 79 \cdot 109 \cdot 157 \cdot 313$. The question is open, and this repository does not
address it.

## The theorem

```lean
open Erdos1052

def statement : Prop :=
  ∀ n : ℕ, (IsUnitaryPerfect n ∧ n.factorization 2 ≤ 6) ↔ n ∈ ({6, 60, 90, 87360} : Set ℕ)

theorem Erdos1052UnitaryPerfect.proof : Erdos1052UnitaryPerfect.statement
```

`Erdos1052.IsUnitaryPerfect` and `Erdos1052.properUnitaryDivisors` come from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures),
file `FormalConjectures/ErdosProblems/1052.lean`, and are imported, not restated:

```lean
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n
```

This project depends on formal-conjectures at commit
[`54914c8e`](https://github.com/google-deepmind/formal-conjectures/tree/54914c8e4fcb429392af49d784274db329ae9feb);
both definitions have the same text on `main` (checked on 2026-12-17).

The statement has the shape of formal-conjectures'
`Erdos1052.erdos_1052.variants.subbarao_warren`, added by commit
[`c2c28eb`](https://github.com/google-deepmind/formal-conjectures/commit/c2c28eba3793231fe74fcd6c23f34ac262fe99eb)
(#9247, 2026-12-10):

```lean
theorem erdos_1052.variants.subbarao_warren (n : ℕ) :
    (IsUnitaryPerfect n ∧ n.factorization 2 ≤ 2) ↔ n ∈ ({6, 60, 90} : Set ℕ)
```

That variant has a Lean proof by Dmitrii Schultsev, Palomar entry
[PALOMAR-2026-12-04-000058](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000058&version=1).
The statement here raises the cutoff from 2 to 6. It is not in formal-conjectures, and implies
the cutoff-2 variant at once.

Points to note:

- `n.factorization 2` is Mathlib's exponent of 2 in `n`; it is `0` for odd `n` and for `n = 0`.
- `n = 0` is not unitary perfect (`0 < n` is part of the definition), so the equivalence holds
  there.
- Odd `n` have $v_2(n) = 0 \le 6$, so the statement includes "there is no odd unitary perfect
  number" (formal-conjectures' `even_of_isUnitaryPerfect`). The proof does not use that lemma,
  whose proof is linked from formal-conjectures but not part of it; the certificate for
  $v_2(n) = 0$ covers odd $n$.

## The method

**The product formula** (`Erdos1052UnitaryPerfect/SigmaStar.lean`). The unitary divisors of
$n = \prod p^{e_p}$ are the products $\prod_{p \in S} p^{e_p}$ over sets $S$ of primes of $n$, so
their sum is $\sigma^*(n) = \prod_p (p^{e_p} + 1)$. Hence $n$ is unitary perfect exactly when

$$\prod_{p \mid n} (p^{e_p} + 1) = 2n.$$

**A sound certificate checker** (`Erdos1052UnitaryPerfect/Checker.lean`). A search state records
what is known about the factorization of $n$: primes with a fixed exponent, primes with a lower
bound on the exponent, and primes that do not divide $n$. A certificate is a binary tree. An inner
node `split p` branches on the next fact about the prime $p$ (it does not divide $n$ or it does;
its exponent equals the current lower bound or exceeds it). A leaf closes its state with one of
four arguments, all read off from the product formula:

- `big`: the fixed components already give $`\sigma^*(n)/n > 2`$;
- `sol`: the fixed components give exactly 2, so $`n`$ is their product, one of the four numbers;
- `div r k`: the prime power $`r^k`$ divides the known part of the left side (the fixed
  components, and a factor 2 for each further odd prime known to divide $`n`$) but not $`2n`$;
- `small B k`: every remaining prime is at least $`B`$, there are at most $`k`$ of them (the factors
  2 on the left cannot exceed $`v_2(2n)`$), and even then $`\sigma^*(n)/n < 2`$.

The checker `check : St → Cert → Bool` is an ordinary Lean function, and `check_sound` proves
that whenever it returns `true` on a state that $n$ satisfies, $n \in \lbrace 6, 60, 90, 87360\rbrace$.
Primality of the numbers it relies on is checked by trial division inside the checker.

**Seven certificates** (`Erdos1052UnitaryPerfect/Proof.lean`), one for each value
$a = v_2(n) = 0, 1, \dots, 6$, with 1, 13, 9, 7, 21, 23 and 51 nodes. Each is accepted by
`decide +kernel`, so Lean's kernel runs the checker on it. The converse direction uses
formal-conjectures' lemmas `isUnitaryPerfect_6`, `_60`, `_90` and `_87360`.

**Regenerating the certificates.** `scripts/erdos1052_search.py` (Python 3, no dependencies)
runs the same search and prints the certificates in Lean syntax:

```bash
python3 scripts/erdos1052_search.py --lean
```

Its output is identical to the seven definitions `cert0` to `cert6` in `Proof.lean`, and it
reports the node counts above on standard error. The script only finds the certificates; it is
not trusted, since Lean checks them.

## Background

- Subbarao and Warren (1966) showed that $6, 60, 90$ are the only unitary perfect numbers with
  $v_2(n) \le 2$. This is formal-conjectures' `subbarao_warren` variant.
- Subbarao, Cook, Newberry and Weber (1972) showed that a unitary perfect number $2^a m$ ($m$ odd)
  other than the known ones has $a \ge 11$, as reported by Wall (1987, 1988). We have not read the
  1972 paper. Since the fifth known number has $a = 18$, this covers the statement here.
- T. Maciejewski's exhaustive search (preprint, Zenodo,
  [10.5281/zenodo.24543262](https://doi.org/10.5281/zenodo.24543262), 2026, not peer reviewed)
  works from the same balance $(2^a + 1) \prod (p^e + 1) = 2^{a+1} \prod p^e$ with search trees
  of this kind. The certificates here come from the script above, which was written without
  reference to that preprint.

## Building

Requires [elan](https://github.com/leanprover/elan). The project pins Lean v4.33.1 and depends
on formal-conjectures at commit `54914c8e`, which brings in Mathlib.

```bash
lake exe cache get
lake build
lake env lean Check.lean
```

`Check.lean` prints the axioms of the proof:

```
'check' depends on axioms: [propext, Classical.choice, Quot.sound]
```

CI runs the same steps and fails unless the list of axioms is exactly these three.

A port to Lean v4.35.0 and Mathlib alone, in the layout of the
[Palomar registry](https://palomar-registry.org/), is in
[erdos1052-unitary-perfect-v2-palomar](https://github.com/tunaovul/erdos1052-unitary-perfect-v2-palomar).

Layout: `Erdos1052UnitaryPerfect/Statement.lean` (the statement),
`Erdos1052UnitaryPerfect/SigmaStar.lean` (the product formula, 126 lines), `Checker.lean` (the
checker and its soundness, 451 lines) and `Proof.lean` (the certificates and the theorem,
75 lines); `scripts/erdos1052_search.py` (the certificate search).

## How it was made

The Lean proof, including the checker and the search script, was written by Claude (Anthropic)
working from the statement alone; I chose the target and approved the statement before any
proving, and the proof was checked by Lean's kernel.

## Credits

- M. V. Subbarao and L. J. Warren, and M. V. Subbarao, T. J. Cook, R. S. Newberry and
  J. M. Weber, for the mathematics; C. R. Wall, for the account of the 1972 result.
- Dmitrii Schultsev, for the Lean proof of the cutoff-2 case.
- [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures),
  for the definitions, the `subbarao_warren` statement and the lemmas used for the converse
  direction, and Mathlib, for everything else.

## References

- M. V. Subbarao and L. J. Warren, *Unitary perfect numbers*, Canad. Math. Bull. 9 (1966),
  147–153.
- M. V. Subbarao, T. J. Cook, R. S. Newberry and J. M. Weber, *On unitary perfect numbers*,
  Delta 3 (1972), no. 1, 22–26.
- C. R. Wall, *On the largest odd component of a unitary perfect number*, Fibonacci Quart. 25
  (1987), 312–316, and *New unitary perfect numbers have at least nine odd components*,
  Fibonacci Quart. 26 (1988), 312–317.
- T. Maciejewski, preprint on unitary perfect numbers, Zenodo,
  [10.5281/zenodo.24543262](https://doi.org/10.5281/zenodo.24543262) (2026), not peer
  reviewed.
- [Erdős problem #1052](https://www.erdosproblems.com/1052)

## License

Apache-2.0 (`LICENSE`). The definitions and the lemmas `isUnitaryPerfect_*` used here come from
formal-conjectures (Apache-2.0, copyright The Formal Conjectures Authors).
