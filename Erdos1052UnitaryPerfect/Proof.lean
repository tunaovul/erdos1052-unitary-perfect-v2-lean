import Erdos1052UnitaryPerfect.Statement
import Erdos1052UnitaryPerfect.Checker

/-!
# Unitary perfect numbers with `v₂(n) ≤ 6` are `6, 60, 90, 87360`

The proof is a verified case analysis. `Erdos1052UnitaryPerfect/SigmaStar.lean` proves
`∏ (p ^ e + 1) = 2 * n` for a unitary perfect `n`; `Erdos1052UnitaryPerfect/Checker.lean`
defines a certificate checker and proves it sound. The seven certificates below (one per value
of `v₂(n)`) were found by `scripts/erdos1052_search.py --lean` and are checked by kernel
reduction.
-/

namespace Erdos1052UnitaryPerfect

open _root_.Erdos1052

def cert0 : Cert :=
  (.small 3 1)

def cert1 : Cert :=
  (.split 3 (.div 3 1 1) (.split 3 .sol (.split 5 (.small 7 1) (.split 5 (.split 7 (.split 3 .sol (.small 11 0)) (.div 2 3 1)) (.small 7 0)))))

def cert2 : Cert :=
  (.split 5 (.div 5 1 2) (.split 3 (.small 7 2) (.split 3 (.split 5 .sol (.small 7 0)) (.small 7 1))))

def cert3 : Cert :=
  (.split 3 (.div 3 1 1) (.split 3 (.div 3 2 1) (.split 5 (.small 7 3) (.small 7 2))))

def cert4 : Cert :=
  (.split 17 (.div 17 1 4) (.split 3 (.split 5 (.small 7 4) (.split 5 (.div 3 1 1) (.small 7 3))) (.split 3 (.split 5 (.small 7 2) (.split 5 (.split 7 (.small 11 1) (.split 7 (.div 2 6 1) (.small 11 0))) (.small 7 1))) (.split 5 (.small 7 3) (.small 7 2)))))

def cert5 : Cert :=
  (.split 3 (.div 3 1 1) (.split 11 (.div 11 1 3) (.split 3 (.split 5 (.split 7 (.small 13 3) (.small 13 2)) (.split 5 (.div 3 2 1) (.split 7 (.small 13 2) (.small 13 1)))) (.split 5 (.split 7 (.small 13 4) (.small 13 3)) (.split 5 (.split 7 (.small 13 3) (.small 13 2)) (.small 7 3))))))

def cert6 : Cert :=
  (.split 5 (.div 5 1 2) (.split 13 (.div 13 1 3) (.split 3 (.split 5 (.div 3 1 1) (.split 7 (.small 11 5) (.small 11 4))) (.split 3 (.split 5 (.split 7 (.split 11 (.split 13 (.div 7 1 2) (.small 17 3)) (.split 11 (.div 3 2 1) (.small 17 2))) (.split 7 (.split 11 (.split 13 .sol (.small 17 0)) (.div 2 8 1)) (.split 11 (.split 13 (.split 17 (.small 19 2) (.small 19 1)) (.small 17 2)) (.split 11 (.div 3 2 1) (.small 17 1))))) (.split 7 (.small 11 3) (.split 7 (.small 11 0) (.small 11 2)))) (.split 5 (.split 7 (.split 3 (.div 5 2 2) (.small 11 4)) (.split 7 (.small 11 1) (.small 11 3))) (.split 7 (.small 11 4) (.small 11 3)))))))

theorem forward {n : ℕ} (h : IsUnitaryPerfect n) (h2 : n.factorization 2 ≤ 6) :
    n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 := by
  obtain ⟨a, ha⟩ : ∃ a, n.factorization 2 = a := ⟨_, rfl⟩
  have key : ∀ (c : Cert) (st : St), check st c = true → st.Sat n →
      (n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360) := check_sound h
  have sat : ∀ a, 1 ≤ a → n.factorization 2 = a → St.Sat n ⟨[(2, a)], [], []⟩ := by
    intro a _ ha
    refine ⟨?_, ?_, ?_⟩ <;> simp [ha]
  rw [ha] at h2
  interval_cases a
  · refine key cert0 ⟨[], [], [2]⟩ (by decide +kernel) ?_
    refine ⟨?_, ?_, ?_⟩ <;> simp [ha]
  · exact key cert1 _ (by decide +kernel) (sat 1 (by norm_num) ha)
  · exact key cert2 _ (by decide +kernel) (sat 2 (by norm_num) ha)
  · exact key cert3 _ (by decide +kernel) (sat 3 (by norm_num) ha)
  · exact key cert4 _ (by decide +kernel) (sat 4 (by norm_num) ha)
  · exact key cert5 _ (by decide +kernel) (sat 5 (by norm_num) ha)
  · exact key cert6 _ (by decide +kernel) (sat 6 (by norm_num) ha)

theorem v2_le_six {n : ℕ} (hn : n ≠ 0) (h : ¬ 2 ^ 7 ∣ n) : n.factorization 2 ≤ 6 := by
  by_contra hcon
  exact h ((Nat.prime_two.pow_dvd_iff_le_factorization hn).2 (by omega))

theorem proof : statement := by
  intro n
  constructor
  · rintro ⟨h, h2⟩
    exact forward h h2
  · intro hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact ⟨isUnitaryPerfect_6, v2_le_six (by norm_num) (by norm_num)⟩
    · exact ⟨isUnitaryPerfect_60, v2_le_six (by norm_num) (by norm_num)⟩
    · exact ⟨isUnitaryPerfect_90, v2_le_six (by norm_num) (by norm_num)⟩
    · exact ⟨isUnitaryPerfect_87360, v2_le_six (by norm_num) (by norm_num)⟩

end Erdos1052UnitaryPerfect
