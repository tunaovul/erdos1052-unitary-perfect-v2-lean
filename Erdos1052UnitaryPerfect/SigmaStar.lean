import FormalConjectures.ErdosProblems.«1052»

/-!
# The unitary divisor sum is `∏ (p ^ e + 1)`

For a unitary perfect `n`: `∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n`.
-/

namespace Erdos1052UnitaryPerfect

open _root_.Erdos1052 Finset

/-- All unitary divisors of `n` (including `n` itself). -/
def unitaryDivisors (n : ℕ) : Finset ℕ := {d ∈ n.divisors | d.Coprime (n / d)}

/-- The prime-power component of `n` at `p`. -/
abbrev comp (n p : ℕ) : ℕ := p ^ n.factorization p

theorem prod_comp_eq {n : ℕ} (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, comp n p = n :=
  Nat.prod_factorization_pow_eq_self hn

theorem sum_unitaryDivisors {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ unitaryDivisors n, d = ∏ p ∈ n.primeFactors, (comp n p + 1) := by
  have hprod : ∀ S ⊆ n.primeFactors,
      (∏ p ∈ S, comp n p) * ∏ p ∈ n.primeFactors \ S, comp n p = n := by
    intro S hS
    rw [mul_comm, Finset.prod_sdiff hS, prod_comp_eq hn]
  have hpos : ∀ S : Finset ℕ, S ⊆ n.primeFactors → 0 < ∏ p ∈ S, comp n p := by
    intro S hS
    exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _
  have hfilter : ∀ S ⊆ n.primeFactors,
      n.primeFactors.filter (· ∣ ∏ p ∈ S, comp n p) = S := by
    intro S hS
    ext q
    simp only [mem_filter]
    constructor
    · rintro ⟨hq, hdvd⟩
      have hqp := Nat.prime_of_mem_primeFactors hq
      obtain ⟨p, hpS, hqp'⟩ := (hqp.prime.dvd_finsetProd_iff _).1 hdvd
      have := (Nat.prime_dvd_prime_iff_eq hqp (Nat.prime_of_mem_primeFactors (hS hpS))).1
        (hqp.dvd_of_dvd_pow hqp')
      exact this ▸ hpS
    · intro hq
      refine ⟨hS hq, dvd_trans ?_ (Finset.dvd_prod_of_mem (fun p => comp n p) hq)⟩
      have hqp := Nat.prime_of_mem_primeFactors (hS hq)
      have hpos' : 0 < n.factorization q :=
        Nat.Prime.factorization_pos_of_dvd hqp hn (Nat.dvd_of_mem_primeFactors (hS hq))
      exact dvd_pow_self q hpos'.ne'
  rw [show (∏ p ∈ n.primeFactors, (comp n p + 1)) = ∏ p ∈ n.primeFactors, (1 + comp n p) from
    Finset.prod_congr rfl fun _ _ => add_comm _ _, Finset.prod_one_add]
  symm
  refine Finset.sum_bij' (fun (S : Finset ℕ) _ => ∏ p ∈ S, comp n p)
    (fun (d : ℕ) _ => n.primeFactors.filter (· ∣ d)) ?_ ?_ ?_ ?_ ?_
  · -- maps into unitary divisors
    intro S hS
    have hS' := Finset.mem_powerset.1 hS
    have h1 := hprod S hS'
    simp only [unitaryDivisors, mem_filter, Nat.mem_divisors]
    refine ⟨⟨Dvd.intro _ h1, hn⟩, ?_⟩
    have : n / ∏ p ∈ S, comp n p = ∏ p ∈ n.primeFactors \ S, comp n p := by
      apply Nat.div_eq_of_eq_mul_right (hpos S hS')
      exact h1.symm
    rw [this]
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hq' := Finset.mem_sdiff.1 hq
    apply Nat.Coprime.pow
    refine (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hS' hp))
      (Nat.prime_of_mem_primeFactors hq'.1)).2 ?_
    rintro rfl
    exact hq'.2 hp
  · intro d _
    exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
  · intro S hS
    exact hfilter S (Finset.mem_powerset.1 hS)
  · intro d hd
    simp only [unitaryDivisors, mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, hcop⟩ := hd
    have hd0 : d ≠ 0 := fun h => hn (by simpa [h] using hdn)
    have hfil : n.primeFactors.filter (· ∣ d) = d.primeFactors := by
      ext q
      simp only [mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hq, -, -⟩, hqd⟩
        exact ⟨hq, hqd, hd0⟩
      · rintro ⟨hq, hqd, -⟩
        exact ⟨⟨hq, hqd.trans hdn, hn⟩, hqd⟩
    rw [hfil]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨c, hc⟩ := hdn
    have hc0 : c ≠ 0 := fun h => hn (by simp [hc, h])
    have hnd : n / d = c := by
      rw [hc]; exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)
    rw [hnd] at hcop
    have hpc : ¬ p ∣ c := fun h => hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hpd h)
    show p ^ n.factorization p = p ^ d.factorization p
    rw [hc, Nat.factorization_mul hd0 hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpc, add_zero]
  · intro S _
    rfl

theorem properUnitaryDivisors_eq {n : ℕ} (hn : 0 < n) :
    properUnitaryDivisors n = (unitaryDivisors n).erase n := by
  ext d
  simp only [properUnitaryDivisors, unitaryDivisors, mem_filter, mem_Ico, mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨-, hlt⟩, hd, hc⟩
    exact ⟨hlt.ne, ⟨hd, hn.ne'⟩, hc⟩
  · rintro ⟨hne, ⟨hd, -⟩, hc⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne⟩, hd, hc⟩

/-- The key equation for a unitary perfect number. -/
theorem prod_eq_two_mul {n : ℕ} (h : IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (comp n p + 1) = 2 * n := by
  obtain ⟨hsum, hn⟩ := h
  rw [← sum_unitaryDivisors hn.ne']
  have hmem : n ∈ unitaryDivisors n := by
    simp [unitaryDivisors, hn.ne', Nat.div_self hn]
  rw [← Finset.add_sum_erase _ _ hmem, ← properUnitaryDivisors_eq hn, hsum]
  ring

end Erdos1052UnitaryPerfect
