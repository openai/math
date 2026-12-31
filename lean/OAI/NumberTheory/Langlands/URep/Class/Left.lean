module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Spectra
public import OAI.NumberTheory.Langlands.EulerData.AnalyticAPI
public import OAI.NumberTheory.Langlands.LocalBasic
public import OAI.NumberTheory.Langlands.TimeMultLemmas
import OAI.NumberTheory.Langlands.ArchFactors
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.LocalEulerFactors
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch

/-!
# Poles of L: cancellation on the left; P3 ana:time
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.URep.Class

open Analysis.Langlands Langlands

open Complex _root_.NumberField

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [FullLocal K] [FullLocalBasic K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

/-- Coefficient time line of parameter t: X∨ in P3, when X has
left time character exp(−itx). -/
def timeCoeff (K : Type) [Group K] [TopologicalSpace K] (t : ℝ) :
    URep.Class (TimeGroup K) :=
  line ((timeChar t).comp (.fst _ _)) (fun _ => norm_timeChar _ _)

private theorem mode_time {K : Type} [Group K] [TopologicalSpace K] (t : ℝ) :
    (TimeMode.irred (1, -t)).val = timeCoeff K t := by
  rw [TimeMode.irred_time]
  rfl

theorem timeMult_timeCoeff (G : Type) [Group G] [TopologicalSpace G] (t u : ℝ) :
    (timeCoeff G t).timeMult u = if u = t then 1 else 0 := by
  erw [← mode_time, timeMult_irred]
  simp

theorem arch_timeCoeff (t : ℝ) (v : InfinitePlace F) :
    (timeCoeff (KF K ι) t).euler.arch v =
      if v.mult = 1 then {I*t} else {I*t, 1+I*t} := by
  erw [euler, Param.fullEuler_arch, timeCoeff, toParam_line, Param.comp_line]
  have e : ((timeChar t).comp (.fst _ _)).comp (Prolong.std K ι v).locInf =
      HasTime.expChar _ (I*t) := by
    ext x : 1
    change timeChar t (((Prolong.std K ι v).locInf x).1) = _
    rw [Prolong.time_locInf]
    rfl
  rw [e, ← Param.one_twist, Param.shifts_twist]
  rcases v.isReal_or_isComplex with h|h
  · have m : v.mult = 1 := InfinitePlace.mult_isReal ⟨v,h⟩
    rw [Param.shifts_one_real (v.absDegree_comp.trans m), ite_eq_left m]
    simp
  · have m : v.mult = 2 := InfinitePlace.mult_isComplex ⟨v,h⟩
    rw [Param.shifts_one_complex (v.absDegree_comp.trans m)]
    simp [m]

theorem localInfinite_timeCoeff (t : ℝ) (v : InfinitePlace F) :
    ((timeCoeff (KF K ι) t).euler.localInfinite v).ord (-(I*t)) = -1 := by
  have a : ∃ n : ℕ, -(I*t) + I*t = -(2*n) := ⟨0, by simp⟩
  have b : ¬ ∃ n : ℕ, -(I*t) + (1+I*t) = -(2*n) := by
    rintro ⟨n,e⟩
    have := congrArg Complex.re e
    simp at this
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  rw [EulerData.localInfinite, arch_timeCoeff, MerUnits.ord_ofShifts]
  have sc (z : ℂ) : ({z} : Multiset ℂ) = z ::ₘ 0 := rfl
  split <;> simp only [Multiset.insert_eq_cons, sc, Multiset.countP_cons, Multiset.countP_zero,
    ite_eq_left a, ite_eq_right b, zero_add, Nat.cast_one]

theorem ord_localInfinite_le (E : URep.Class (ZF K ι)) (t : ℝ) (v : InfinitePlace F) :
    (E.euler.localInfinite v).ord (-(I*t)) ≤ -(E.timeMult t : ℤ) := by
  have hn (E : URep.Class (ZF K ι)) : (E.euler.localInfinite v).ord (-(I*t)) ≤ 0 :=
    MerUnits.ord_ofShifts_nonpos ..
  induction E using mode_induction with
  | zero => simpa using hn 0
  | mode m =>
    rw [timeMult_irred]
    split
    · next h =>
      have me : m = (1, -t) := Prod.ext h.1 (by simp [h.2])
      rw [me, mode_time, localInfinite_timeCoeff]
      simp
    · simpa using hn _
  | add X Y x y =>
    have ae : (X + Y).euler.arch v = X.euler.arch v + Y.euler.arch v := by
      simp [euler, Param.fullEuler_arch]
    rw [EulerData.localInfinite, ae, MerUnits.ofShifts_add, MerUnits.ord_mul, timeMult_add,
      Nat.cast_add, neg_add]
    exact add_le_add x y

theorem ord_archFactor_le (E : URep.Class (ZF K ι)) (t : ℝ) :
    E.euler.archFactor.ord (-(I*t)) ≤ -(E.timeMult t : ℤ) := by
  rw [EulerData.archFactor_eq_prod, MerUnits.ord_prod]
  calc
    _ ≤ ∑ _v : InfinitePlace F, -(E.timeMult t : ℤ) :=
      Finset.sum_le_sum fun v _ => ord_localInfinite_le E t v
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, neg_le_neg_iff]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast Fintype.card_pos)

open Langlands.EulerData

variable {m : ℝ → ℕ}

theorem ord_L_timeCoeff (t : ℝ)
    (h : (timeCoeff (KF K ι) t).euler.AnalyticLaw
      (signedSpectrum m (timeCoeff (KF K ι) t).timeMult)) :
    (timeCoeff (KF K ι) t).euler.L.ord (-(I*t)) =
      Fintype.card (InfinitePlace F) - (1 : ℤ) := by
  have e : (timeCoeff (KF K ι) t).euler.completed.ord (-(I*t)) = -1 := by
    rw [h.ord]
    simp [signedSpectrum, timeMult_timeCoeff]
  rw [EulerData.ord_completed, EulerData.archFactor_eq_prod, MerUnits.ord_prod] at e
  simp only [localInfinite_timeCoeff, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
  linarith

theorem analyticAt_L (E : URep.Class (ZF K ι))
    (h : E.euler.AnalyticLaw (signedSpectrum m E.timeMult))
    {s : ℂ} (hs : s.re ≠ 1) : AnalyticAt ℂ E.euler.L s := by
  rw [← MerUnits.ord_nonneg_iff]
  suffices E.euler.archFactor.ord s ≤ E.euler.completed.ord s by
    simpa [EulerData.ord_completed] using this
  rw [h.ord]
  by_cases hz : s.re = 0
  · simpa [signedSpectrum, hz, show I * ↑s.im = s by apply Complex.ext <;> simp [hz]] using
      E.ord_archFactor_le (-s.im)
  · apply le_trans (EulerData.ord_archFactor_nonpos ..)
    rw [signedSpectrum]
    split
    · exact_mod_cast Nat.zero_le _
    · simp [hs, hz]

end OAI.NumberTheory.Langlands.URep.Class
