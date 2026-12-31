module

public import OAI.NumberTheory.Langlands.Param.ArchGamma
public import OAI.NumberTheory.Langlands.UnitaryDefs
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.Param.Rigidity
import OAI.NumberTheory.Langlands.ArchFactors

/-!
# Detecting multiplicity by the divisor
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open ArchBlock MerUnits

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

private theorem trivial_of_zero_shift {b : ArchBlock} (hd : b.degree = absDegree K)
    (hu : b.Unitary) (hz : 0 ∈ b.shifts) : b.param K = 1 := by
  cases b with
  | real e t =>
    have ht : t.re = 0 := hu
    fin_cases e <;> simp [ArchBlock.shifts] at hz
    · subst t
      exact param_real_zero hd.symm
    · have := congrArg Complex.re hz
      simp [ht] at this
  | plane k t =>
    have ht : t.re = 0 := hu
    have hp : (0 : ℝ) < k.val := by positivity
    simp [ArchBlock.shifts] at hz
    rcases hz with h | h <;> have := congrArg Complex.re h <;>
      simp [ht] at this <;> linarith
  | complex m t =>
    have ht : t.re = 0 := hu
    simp only [ArchBlock.shifts, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hz
    rcases hz with h | h
    · have := congrArg Complex.re h
      have hm : m = 0 := by simpa [ht] using this.symm
      subst m
      simp at h
      subst t
      exact param_complex_zero hd.symm
    · have := congrArg Complex.re h
      simp [ht] at this
      linarith [abs_nonneg (m : ℝ)]

variable {P Q : Param (LocalWeil K)}

theorem Unitary.count_shifts_zero (hp : P.Unitary) :
    P.shifts.count 0 = (1 : Param (LocalWeil K)).homDim P := by
  classical
  induction P using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ =>
    obtain ⟨ha, hb⟩ := unitary_add.mp hp
    simp [h₁ ha, h₂ hb]
  | block b hd =>
    rw [simple_one.homDim (simple_param hd)]
    split
    · next h =>
        rw [← h]
        rcases absDegree_arch K with hr | hc
        · simp [shifts_one_real hr]
        · simp [shifts_one_complex hc]
    · next h =>
        rw [shifts_param hd, Multiset.count_eq_zero]
        exact fun hz => h (trivial_of_zero_shift hd ((unitary_param hd).mp hp) hz).symm

theorem Unitary.ord_archL_right (hp : P.Unitary) {s : ℂ} (hs : 0 ≤ s.re) :
    P.archL.ord s = -(P.shifts.count (-s) : ℤ) := by
  classical
  rw [archL, ord_ofShifts]
  congr 2
  unfold Multiset.count
  apply Multiset.countP_congr rfl
  intro z hz
  apply propext
  constructor
  · rintro ⟨n, he⟩
    have hh := congrArg Complex.re he
    simp at hh
    have hn : (n : ℝ) = 0 := by
      linarith [hp.shifts_re_nonneg hz, Nat.cast_nonneg (α := ℝ) n]
    have hn' : n = 0 := by exact_mod_cast hn
    subst n
    simp at he
    exact (eq_neg_of_add_eq_zero_right he).symm
  · rintro rfl
    exact ⟨0, by simp⟩

theorem Unitary.ord_archL_pos (hp : P.Unitary) {s : ℂ} (hs : 0 < s.re) :
    P.archL.ord s = 0 :=
  ord_ofShifts_eq_zero fun _ hz => add_pos_of_pos_of_nonneg hs (hp.shifts_re_nonneg hz)

theorem Unitary.ord_archL_zero (hp : P.Unitary) :
    P.archL.ord 0 = -((1 : Param (LocalWeil K)).homDim P : ℤ) := by
  rw [hp.ord_archL_right (by simp), neg_zero, hp.count_shifts_zero]

theorem Unitary.ord_archGamma_zero (hp : P.Unitary) :
    P.archGamma.ord 0 = ((1 : Param (LocalWeil K)).homDim P : ℤ) := by
  rw [ord_archGamma, hp.dual.ord_archL_pos (by simp), hp.ord_archL_zero]
  simp

theorem Unitary.ord_archGamma_tensor (hp : P.Unitary) (hq : Q.Unitary) :
    (P.dual * Q).archGamma.ord 0 = (P.homDim Q : ℤ) := by
  rw [(hp.dual.mul hq).ord_archGamma_zero, ← hp.homDim_eq hq]

end OAI.NumberTheory.Langlands.Param
