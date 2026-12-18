import Erdos1052UnitaryPerfect.SigmaStar

/-!
# A certificate checker for unitary perfect numbers with prescribed 2-adic valuation

A state records partial knowledge of the factorization of `n`: primes with a known exponent
(`fixed`), primes with a lower bound on the exponent (`opens`) and primes not dividing `n`
(`excl`). A certificate is a case-split tree whose leaves are closed by one of four arguments,
all read off from `∏ (p ^ e + 1) = 2 * n`:

* `big`: the known components already give `σ*(n)/n > 2`;
* `sol`: the known components give exactly `2`, so `n` is their product;
* `div`: a prime power divides the known part of the left side but not `2 * n`;
* `small`: all remaining primes are `≥ B`, there are at most `k` of them (2-adic count), and
  even then `σ*(n)/n < 2`.

`check_sound` proves that a certificate accepted by `check` forces `n ∈ {6, 60, 90, 87360}`.
-/

namespace Erdos1052UnitaryPerfect

open _root_.Erdos1052 Finset

inductive Cert where
  | big
  | sol
  | div (r k s : ℕ)
  | small (B k : ℕ)
  | split (p : ℕ) (c₁ c₂ : Cert)

structure St where
  fixed : List (ℕ × ℕ)
  opens : List (ℕ × ℕ)
  excl : List ℕ

def nodupB : List ℕ → Bool
  | [] => true
  | x :: l => !(l.contains x) && nodupB l

theorem nodup_of_nodupB : ∀ l : List ℕ, nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.2 ⟨h.1, nodup_of_nodupB l h.2⟩

def isPrimeB (r s : ℕ) : Bool :=
  decide (2 ≤ r) && decide (r < (s + 1) * (s + 1)) &&
    (List.range (s + 1)).all (fun d => decide (d < 2) || r % d != 0)

theorem prime_of_isPrimeB {r s : ℕ} (h : isPrimeB r s = true) : r.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hms hdvd => ?_⟩
  have hm2 : m * m ≤ r := Nat.le_sqrt.1 hms
  have hms' : m < s + 1 := by
    by_contra hcon
    have : (s + 1) * (s + 1) ≤ m * m := Nat.mul_le_mul (not_lt.1 hcon) (not_lt.1 hcon)
    omega
  rcases hall m hms' with h' | h'
  · omega
  · exact h' (Nat.mod_eq_zero_of_dvd hdvd)

def compositeB (x : ℕ) : Bool :=
  decide (x < 2) || (List.range x).any (fun d => decide (2 ≤ d) && x % d == 0)

theorem not_prime_of_compositeB {x : ℕ} (h : compositeB x = true) : ¬ x.Prime := by
  simp only [compositeB, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq] at h
  intro hp
  rcases h with h | ⟨d, hd, hd2, hmod⟩
  · exact absurd hp.two_le (by omega)
  · rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1 <;> omega

namespace St

def Sat (n : ℕ) (st : St) : Prop :=
  (∀ x ∈ st.fixed, n.factorization x.1 = x.2) ∧
  (∀ x ∈ st.opens, x.2 ≤ n.factorization x.1) ∧
  (∀ p ∈ st.excl, n.factorization p = 0)

def fkeys (st : St) : List ℕ := st.fixed.map Prod.fst
def okeys (st : St) : List ℕ := st.opens.map Prod.fst

def exp (st : St) (r : ℕ) : Option ℕ :=
  match st.fixed.find? (fun x => x.1 == r) with
  | some x => some x.2
  | none => if st.excl.contains r then some 0 else none

def wf (st : St) : Bool :=
  nodupB st.fkeys && nodupB st.okeys && st.fkeys.all (fun p => !st.okeys.contains p) &&
    !st.okeys.contains 2 && st.fixed.all (fun x => decide (1 ≤ x.2)) &&
    st.opens.all (fun x => decide (1 ≤ x.2)) && (st.exp 2).isSome

def D (st : St) : ℕ := (st.fixed.map fun x => x.1 ^ x.2 + 1).prod
def Q (st : St) : ℕ := (st.fixed.map fun x => x.1 ^ x.2).prod
def OE1 (st : St) : ℕ := (st.opens.map fun x => x.1 ^ x.2 + 1).prod
def OE (st : St) : ℕ := (st.opens.map fun x => x.1 ^ x.2).prod

def smallDecided (st : St) (B : ℕ) : Bool :=
  (List.range B).all fun x =>
    st.fkeys.contains x || st.okeys.contains x || st.excl.contains x || compositeB x

end St

def check : St → Cert → Bool
  | st, .big => st.wf && decide (2 * st.Q < st.D)
  | st, .sol => st.wf && st.opens.isEmpty && decide (st.D = 2 * st.Q) &&
      decide (st.Q = 6 ∨ st.Q = 60 ∨ st.Q = 90 ∨ st.Q = 87360)
  | st, .div r k s => st.wf && isPrimeB r s &&
      (match st.exp r with
        | some e => decide (e + (if r = 2 then 1 else 0) < k)
        | none => false) &&
      decide (r ^ k ∣ st.D * 2 ^ st.opens.length)
  | st, .small B k => st.wf && st.smallDecided B &&
      (match st.exp 2 with
        | some a => decide (2 ^ (a + 2) ∣ st.D * 2 ^ (st.opens.length + (k + 1)))
        | none => false) &&
      decide (st.D * st.OE1 * (B + 1) ^ k < 2 * st.Q * st.OE * B ^ k)
  | st, .split p c₁ c₂ =>
      match st.opens.find? (fun x => x.1 == p) with
      | some x =>
          check { st with fixed := x :: st.fixed, opens := st.opens.erase x } c₁ &&
          check { st with opens := (x.1, x.2 + 1) :: st.opens.erase x } c₂
      | none =>
          check { st with excl := p :: st.excl } c₁ &&
          check { st with opens := (p, 1) :: st.opens } c₂

/- ### Soundness -/

theorem St.exp_sound {n : ℕ} {st : St} (hs : st.Sat n) {r e : ℕ} (h : st.exp r = some e) :
    n.factorization r = e := by
  unfold St.exp at h
  split at h
  · rename_i x hx
    have hmem := List.mem_of_find?_eq_some hx
    have hx1 : x.1 = r := by simpa using List.find?_some hx
    simp only [Option.some.injEq] at h
    rw [← hx1, ← h]
    exact hs.1 x hmem
  · split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      rw [← h]
      exact hs.2.2 r (by simpa using hc)
    · exact absurd h (by simp)

theorem mem_primeFactors_of_factorization_pos {n p : ℕ} (h : 1 ≤ n.factorization p) :
    p ∈ n.primeFactors := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  omega

theorem list_prod_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem list_prod_pos {α : Type} (l : List α) (f : α → ℕ) (h : ∀ x ∈ l, 0 < f x) :
    0 < (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem two_pow_dvd_list_prod {α : Type} (l : List α) (f : α → ℕ) (h : ∀ x ∈ l, 2 ∣ f x) :
    2 ^ l.length ∣ (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_dvd_mul (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem two_dvd_comp_add_one {n p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : 2 ∣ comp n p + 1 := by
  have hodd : Odd p := hp.odd_of_ne_two h2
  exact (Odd.add_odd (hodd.pow) odd_one).two_dvd

/-- Everything the leaves need, extracted from the key equation. -/
theorem core {n : ℕ} (h : IsUnitaryPerfect n) {st : St} (hs : st.Sat n) (hw : st.wf = true) :
    ∃ U : Finset ℕ,
      st.D * (st.opens.map fun x => comp n x.1 + 1).prod * ∏ u ∈ U, (comp n u + 1) = 2 * n ∧
      st.Q * (st.opens.map fun x => comp n x.1).prod * ∏ u ∈ U, comp n u = n ∧
      (∀ u ∈ U, u.Prime ∧ u ≠ 2 ∧ u ∉ st.fkeys ∧ u ∉ st.okeys ∧ u ∉ st.excl ∧ u ∈ n.primeFactors) ∧
      (∀ x ∈ st.opens, x.1.Prime ∧ x.1 ≠ 2) := by
  have hn : n ≠ 0 := h.2.ne'
  simp only [St.wf, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨hnf, hno⟩, hdisj⟩, h2o⟩, hfpos⟩, hopos⟩, h2dec⟩ := hw
  have hnf' := nodup_of_nodupB _ hnf
  have hno' := nodup_of_nodupB _ hno
  have hFsub : st.fkeys.toFinset ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
    exact mem_primeFactors_of_factorization_pos (by rw [hs.1 x hx]; exact hfpos x hx)
  have hOsub : st.okeys.toFinset ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
    exact mem_primeFactors_of_factorization_pos ((hopos x hx).trans (hs.2.1 x hx))
  have hFO : Disjoint st.fkeys.toFinset st.okeys.toFinset := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact hdisj p (List.mem_toFinset.1 hp) (List.mem_toFinset.1 hp')
  set U := n.primeFactors \ (st.fkeys.toFinset ∪ st.okeys.toFinset) with hU
  have hsplit : ∀ f : ℕ → ℕ, ∏ p ∈ n.primeFactors, f p =
      (st.fixed.map fun x => f x.1).prod * (st.opens.map fun x => f x.1).prod * ∏ u ∈ U, f u := by
    intro f
    rw [← Finset.prod_sdiff (Finset.union_subset hFsub hOsub), Finset.prod_union hFO,
      List.prod_toFinset _ hnf', List.prod_toFinset _ hno', mul_comm]
    simp [St.fkeys, St.okeys, List.map_map, Function.comp_def, hU]
  have hD : (st.fixed.map fun x => comp n x.1 + 1).prod = st.D := by
    unfold St.D
    congr 1
    exact List.map_congr_left fun x hx => by rw [comp, hs.1 x hx]
  have hQ : (st.fixed.map fun x => comp n x.1).prod = st.Q := by
    unfold St.Q
    congr 1
    exact List.map_congr_left fun x hx => by rw [comp, hs.1 x hx]
  have h2key : 2 ∈ st.fkeys ∨ 2 ∈ st.excl := by
    unfold St.exp at h2dec
    split at h2dec
    · rename_i x hx
      left
      have hx1 : x.1 = 2 := by simpa using List.find?_some hx
      exact List.mem_map.2 ⟨x, List.mem_of_find?_eq_some hx, hx1⟩
    · split at h2dec
      · rename_i hc
        right
        simpa using hc
      · simp at h2dec
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · rw [← prod_eq_two_mul h, hsplit, hD]
  · conv_rhs => rw [← prod_comp_eq hn]
    rw [hsplit, hQ]
  · intro u hu
    rw [hU, Finset.mem_sdiff, Finset.mem_union, not_or, List.mem_toFinset, List.mem_toFinset] at hu
    obtain ⟨huP, huF, huO⟩ := hu
    have hue : u ∉ st.excl := by
      intro hmem
      have := hs.2.2 u hmem
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at huP
      exact huP this
    refine ⟨Nat.prime_of_mem_primeFactors huP, ?_, huF, huO, hue, huP⟩
    rintro rfl
    rcases h2key with h' | h'
    · exact huF h'
    · exact hue h'
  · intro x hx
    have hmem : x.1 ∈ st.okeys := List.mem_map.2 ⟨x, hx, rfl⟩
    refine ⟨Nat.prime_of_mem_primeFactors (hOsub (List.mem_toFinset.2 hmem)), ?_⟩
    intro h2
    exact h2o (h2 ▸ hmem)

theorem arith_big {D Q X X' Y Y' n : ℕ} (e1 : D * X * Y = 2 * n) (e2 : Q * X' * Y' = n)
    (hX : X' ≤ X) (hY : Y' ≤ Y) (hX' : 0 < X') (hY' : 0 < Y') : D ≤ 2 * Q := by
  by_contra hcon
  have h1 : 2 * Q + 1 ≤ D := by omega
  have h2 : (2 * Q + 1) * (X' * Y') ≤ D * (X * Y) := Nat.mul_le_mul h1 (Nat.mul_le_mul hX hY)
  have hp : 0 < X' * Y' := Nat.mul_pos hX' hY'
  subst e2
  nlinarith

theorem arith_small {D Q X X' Y Y' XE XE1 Bk B1k n : ℕ} (e1 : D * X * Y = 2 * n)
    (e2 : Q * X' * Y' = n) (hX : X * XE ≤ XE1 * X') (hY : Y * Bk ≤ B1k * Y')
    (hX' : 0 < X') (hY' : 0 < Y') : 2 * Q * XE * Bk ≤ D * XE1 * B1k := by
  have hp : 0 < X' * Y' := Nat.mul_pos hX' hY'
  apply Nat.le_of_mul_le_mul_right _ hp
  calc 2 * Q * XE * Bk * (X' * Y') = D * (X * XE) * (Y * Bk) := by
        subst e2
        calc 2 * Q * XE * Bk * (X' * Y') = 2 * (Q * X' * Y') * (XE * Bk) := by ring
          _ = D * X * Y * (XE * Bk) := by rw [e1]
          _ = D * (X * XE) * (Y * Bk) := by ring
    _ ≤ D * (XE1 * X') * (B1k * Y') := Nat.mul_le_mul (Nat.mul_le_mul_left _ hX) hY
    _ = D * XE1 * B1k * (X' * Y') := by ring

theorem le_of_pow_dvd_two_mul {n r k e : ℕ} (hn : n ≠ 0) (hr : r.Prime)
    (he : n.factorization r = e) (h : r ^ k ∣ 2 * n) : k ≤ e + (if r = 2 then 1 else 0) := by
  have h1 := (hr.pow_dvd_iff_le_factorization (Nat.mul_ne_zero two_ne_zero hn)).1 h
  rw [Nat.factorization_mul two_ne_zero hn, Finsupp.add_apply, he,
    Nat.prime_two.factorization, Finsupp.single_apply] at h1
  split_ifs at h1 ⊢ <;> omega

theorem comp_pos {n p : ℕ} (hp : p.Prime) : 0 < comp n p := pow_pos hp.pos _

theorem check_sound {n : ℕ} (h : IsUnitaryPerfect n) :
    ∀ (c : Cert) (st : St), check st c = true → st.Sat n →
      (n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360) := by
  have hn : n ≠ 0 := h.2.ne'
  intro c
  induction c with
  | big =>
    intro st hc hs
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hw, hlt⟩ := hc
    obtain ⟨U, e1, e2, hU, hO⟩ := core h hs hw
    have := arith_big e1 e2
      (list_prod_le _ _ _ fun x _ => Nat.le_succ _)
      (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun u _ => Nat.le_succ _)
      (list_prod_pos _ _ fun x hx => comp_pos (hO x hx).1)
      (Finset.prod_pos fun u hu => comp_pos (hU u hu).1)
    omega
  | sol =>
    intro st hc hs
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hc
    obtain ⟨⟨⟨hw, hop⟩, hD⟩, hQ⟩ := hc
    obtain ⟨U, e1, e2, hU, hO⟩ := core h hs hw
    simp only [hop, List.map_nil, List.prod_nil, mul_one] at e1 e2
    have hQ0 : 0 < st.Q := by
      rcases Nat.eq_zero_or_pos st.Q with h0 | h0
      · rw [h0, zero_mul] at e2
        exact absurd e2.symm hn
      · exact h0
    have hYY : ∏ u ∈ U, (comp n u + 1) = ∏ u ∈ U, comp n u := by
      have : 2 * st.Q * ∏ u ∈ U, (comp n u + 1) = 2 * st.Q * ∏ u ∈ U, comp n u := by
        rw [← hD, e1, hD, mul_assoc, e2]
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hUe : U = ∅ := by
      by_contra hne
      have := Finset.prod_lt_prod_of_nonempty (s := U) (f := fun u => comp n u)
        (g := fun u => comp n u + 1) (fun u hu => comp_pos (hU u hu).1)
        (fun u _ => Nat.lt_succ_self _) (Finset.nonempty_iff_ne_empty.2 hne)
      omega
    rw [hUe, Finset.prod_empty, mul_one] at e2
    rw [← e2]
    exact hQ
  | div r k s =>
    intro st hc hs
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hw, hpr⟩, hexp⟩, hdvd⟩ := hc
    obtain ⟨U, e1, e2, hU, hO⟩ := core h hs hw
    have hr := prime_of_isPrimeB hpr
    have h2n : r ^ k ∣ 2 * n := by
      rw [← e1]
      exact (hdvd.trans (Nat.mul_dvd_mul_left _
        (two_pow_dvd_list_prod _ _ fun x hx => two_dvd_comp_add_one (hO x hx).1 (hO x hx).2))).trans
        (Dvd.intro _ rfl)
    cases hex : st.exp r with
    | none => simp [hex] at hexp
    | some e =>
      simp only [hex, decide_eq_true_eq] at hexp
      have := le_of_pow_dvd_two_mul hn hr (St.exp_sound hs hex) h2n
      omega
  | small B k =>
    intro st hc hs
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hw, hsd⟩, hcnt⟩, hlt⟩ := hc
    obtain ⟨U, e1, e2, hU, hO⟩ := core h hs hw
    exfalso
    -- every unknown prime is at least `B`
    have hUB : ∀ u ∈ U, B ≤ comp n u := by
      intro u hu
      obtain ⟨hup, -, huF, huO, huE, hmem⟩ := hU u hu
      have hBu : B ≤ u := by
        by_contra hcon
        simp only [St.smallDecided, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          List.contains_eq_mem, decide_eq_true_eq] at hsd
        rcases hsd u (not_le.1 hcon) with ((h' | h') | h') | h'
        · exact huF h'
        · exact huO h'
        · exact huE h'
        · exact not_prime_of_compositeB h' hup
      have hupos : n.factorization u ≠ 0 := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hmem
        exact hmem
      exact hBu.trans (Nat.le_self_pow hupos u)
    -- there are at most `k` of them
    have hcard : U.card ≤ k := by
      by_contra hcon
      cases hex : st.exp 2 with
      | none => simp [hex] at hcnt
      | some a =>
        simp only [hex, decide_eq_true_eq] at hcnt
        have h2U : 2 ^ U.card ∣ ∏ u ∈ U, (comp n u + 1) := by
          rw [← Finset.prod_const]
          exact Finset.prod_dvd_prod_of_dvd _ _ fun u hu =>
            two_dvd_comp_add_one (hU u hu).1 (hU u hu).2.1
        have h2n : 2 ^ (a + 2) ∣ 2 * n := by
          rw [← e1]
          refine hcnt.trans ?_
          have hle : st.opens.length + (k + 1) ≤ st.opens.length + U.card := by omega
          refine (Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 hle)).trans ?_
          rw [pow_add, ← mul_assoc]
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _
            (two_pow_dvd_list_prod _ _ fun x hx =>
              two_dvd_comp_add_one (hO x hx).1 (hO x hx).2)) h2U
        have := le_of_pow_dvd_two_mul hn Nat.prime_two (St.exp_sound hs hex) h2n
        simp at this
    have hX : (st.opens.map fun x => comp n x.1 + 1).prod * st.OE ≤
        st.OE1 * (st.opens.map fun x => comp n x.1).prod := by
      unfold St.OE St.OE1
      rw [← List.prod_map_mul, ← List.prod_map_mul]
      apply list_prod_le
      intro x hx
      have hle : x.1 ^ x.2 ≤ comp n x.1 := Nat.pow_le_pow_right (hO x hx).1.pos (hs.2.1 x hx)
      nlinarith
    have hY : (∏ u ∈ U, (comp n u + 1)) * B ^ k ≤ (B + 1) ^ k * ∏ u ∈ U, comp n u := by
      have h1 : (∏ u ∈ U, (comp n u + 1)) * B ^ U.card ≤ (B + 1) ^ U.card * ∏ u ∈ U, comp n u := by
        rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
          ← Finset.prod_mul_distrib]
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro u hu
        have := hUB u hu
        nlinarith
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hcard
      have h2 : B ^ d ≤ (B + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ _) _
      calc (∏ u ∈ U, (comp n u + 1)) * B ^ (U.card + d)
          = (∏ u ∈ U, (comp n u + 1)) * B ^ U.card * B ^ d := by rw [pow_add, mul_assoc]
        _ ≤ (B + 1) ^ U.card * (∏ u ∈ U, comp n u) * (B + 1) ^ d := Nat.mul_le_mul h1 h2
        _ = (B + 1) ^ (U.card + d) * ∏ u ∈ U, comp n u := by rw [pow_add]; ring
    have := arith_small e1 e2 hX hY
      (list_prod_pos _ _ fun x hx => comp_pos (hO x hx).1)
      (Finset.prod_pos fun u hu => comp_pos (hU u hu).1)
    omega
  | split p c₁ c₂ ih₁ ih₂ =>
    intro st hc hs
    unfold check at hc
    split at hc
    · rename_i x hx
      rw [Bool.and_eq_true] at hc
      have hmem := List.mem_of_find?_eq_some hx
      have hsub : ∀ y ∈ st.opens.erase x, y.2 ≤ n.factorization y.1 :=
        fun y hy => hs.2.1 y (List.mem_of_mem_erase hy)
      rcases (hs.2.1 x hmem).eq_or_lt with heq | hlt
      · refine ih₁ _ hc.1 ⟨?_, hsub, hs.2.2⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact heq.symm
        · exact hs.1 y hy
      · refine ih₂ _ hc.2 ⟨hs.1, ?_, hs.2.2⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hlt
        · exact hsub y hy
    · rw [Bool.and_eq_true] at hc
      rcases Nat.eq_zero_or_pos (n.factorization p) with h0 | h0
      · refine ih₁ _ hc.1 ⟨hs.1, hs.2.1, ?_⟩
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact h0
        · exact hs.2.2 q hq
      · refine ih₂ _ hc.2 ⟨hs.1, ?_, hs.2.2⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h0
        · exact hs.2.1 y hy

end Erdos1052UnitaryPerfect
