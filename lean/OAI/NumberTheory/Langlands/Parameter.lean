module

public import OAI.NumberTheory.Langlands.TateBasic
public import OAI.NumberTheory.Langlands.Param.Family
public import OAI.NumberTheory.Langlands.PureAPI
public import OAI.NumberTheory.Langlands.Param.TimeTrivial
public import OAI.NumberTheory.Langlands.ParamTwist
public import OAI.NumberTheory.Langlands.UnitaryCore
public import OAI.NumberTheory.Langlands.ParamFamily.Euler
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Analytic bridge from unitary normalization
-/

public section

/-!
## Shifting functional equations and divisor statements

Transport between pure geometric normalization of weight w,
and unitary normalization.
-/

namespace OAI.NumberTheory.Langlands.MerUnits

variable {A B : MerUnits} {ε : ℂˣ}

theorem norm_sign_of_reflect (s : ℂ)
    (h : A = const ε * A.reflect s) : ε = 1 ∨ ε = -1 := by
  have href : A.reflect s = const ε * A := by simpa using congrArg (reflect s) h
  have he : const (ε^2) = 1 := by
    rw [href, ← mul_assoc, ← map_mul, ← pow_two] at h
    exact mul_right_cancel (h.symm.trans (one_mul _).symm)
  have he' : (ε : ℂ)^2 = 1 := by simpa using congrArg (fun z : MerUnits => z 0) he
  exact ((sq_eq_one_iff).mp he').imp Units.ext Units.ext

theorem shift_reflect {u u' t : ℂ}
    (h : A = const ε * B.reflect 1) (ht : 1 - u = t + u') :
    A.translate u = const ε * (B.translate u').reflect t := by
  rw [h, map_mul, translate_const, translate_reflect, reflect_translate, ht]

end OAI.NumberTheory.Langlands.MerUnits

namespace OAI.NumberTheory.Langlands.EulerData

variable {F : Type} [Field F] [NumberField F]
  {D E : EulerData F} {w : ℤ} {t : ℕ}

/-- Input from unitary-normalized analytic statement in the case
with only trivial time frequencies. -/
structure CentralDivisor (E : EulerData F) (t : ℕ) : Prop where
  tempered : E.Tempered
  continuation : E.HasContinuation
  left : E.completedCentered.ord 0 = -(t : ℤ)
  right : E.completedCentered.ord 1 = -(t : ℤ)
  poles {s : ℂ} : E.completedCentered.ord s < 0 → s = 0 ∨ s = 1
  zeros {s : ℂ} : 0 < E.completedCentered.ord s → s.re = 1 / 2
  right_L : E.L.ord 1 = -(t : ℤ)
  poles_L {s : ℂ} : E.L.ord s < 0 → s = 1

private theorem shift_aux
    (h : CentralDivisor E t)
    (hc : D.HasContinuation) (hg : D.HasGrowth ((w : ℝ) / 2))
    (ha : ∀ a ∈ D.shifts, a.im = 0 ∧ -(w : ℝ) / 2 ≤ a.re)
    (hL : D.L = E.L.translate (-(w/2)))
    (hD : D.Lambda w = E.completedCentered.translate (-(w/2))) :
    PureLaw D w t where
  continuation := hc
  growth := hg
  arch := ha
  left := by rw [hD, MerUnits.ord_translate]; simpa using h.left
  right := by
    rw [hD, MerUnits.ord_translate, show (w : ℂ)/2+1 + -(w/2) = 1 by ring, h.right]
  right_L := by
    rw [hL, MerUnits.ord_translate, show (w : ℂ)/2+1 + -(w/2) = 1 by ring, h.right_L]
  poles {s} hs := by
    rw [hD, MerUnits.ord_translate] at hs
    rcases h.poles hs with r | r
    · left; linear_combination r
    · right; linear_combination r
  poles_L {s} hs := by
    rw [hL, MerUnits.ord_translate] at hs
    linear_combination h.poles_L hs
  zeros {s} hs := by
    rw [hD, MerUnits.ord_translate] at hs
    have r := h.zeros hs
    simp at r
    linear_combination r

theorem _root_.OAI.NumberTheory.Langlands.FRep.pureData_shifts_im [PeriodRings] [LocalWDData]
    {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)) (ι : QpBar p ≃+* ℂ) (a : ℂ)
    (ha : a ∈ (X.pureData ι w).shifts) : a.im = 0 := by
  rw [shifts, Multiset.mem_sum] at ha
  obtain ⟨v, _, ha⟩ := ha
  rw [FRep.pureData_arch, Multiset.mem_map] at ha
  obtain ⟨_, _, rfl⟩ := ha
  simp

end OAI.NumberTheory.Langlands.EulerData

namespace OAI.NumberTheory.Langlands.FRep

variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F)) {w : ℤ}

theorem tateRank_homDim (hw : Even w) :
    X.tateRank w = (tateLine F p (-(w/2))).homDim X.ss := by
  symm
  rw [tateRank, ite_eq_left hw, homDim_eq_invariant]
  have d := dual_tateLine F p (-(w/2))
  rw [neg_neg] at d
  exact ((d.tensor (Iso.refl _)).trans ((tensor_comm ..).trans (tensor_tateLine ..))).h0

/-- Composition factor multiplicity at even weight. -/
theorem tateRank_count [DecidableEq (Irr (QpBar p) (AbsGal F))] (hw : Even w) :
    X.tateRank w = X.factors.count
      ((tateLine F p (-(w/2))).irr (simple_of_dim_one (dim_tateLine ..))) := by
  rw [X.tateRank_homDim hw, ← X.factors_ss, X.semisimple_ss.count_eq_homDim]
  exact (out_cl _).symm.homDim (Iso.refl _)

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.EulerData

variable {F : Type} [Field F] [NumberField F]
  {D E : EulerData F} {w : ℤ} {t : ℕ}

theorem Lambda_of_unitary (h : D.translate (w/2) = E) (hc : E.HasContinuation) :
    D.Lambda w = E.completedCentered.translate (-(w/2)) := by
  have hh : E.translate (-(w/2)) = D := by rw [← h, translate_translate]; simp
  rw [← hh, Lambda, hc.L_translate, conductorFactor_translate, archFactor_translate,
    completedCentered, map_mul, map_mul, MerUnits.translate_translate,
    show -(((w:ℂ)+1)/2) = -(w/2) + -(1/2) by ring]

theorem PureLaw.of_central (h : CentralDivisor E t)
    (ha : ∀ a ∈ D.shifts, a.im = 0) (ht : D.translate (w/2) = E) :
    PureLaw D w t := by
  have hh : E.translate (-(w/2)) = D := by rw [← ht, translate_translate]; simp
  refine shift_aux h (hh ▸ h.continuation.translate _) ?_ ?_ ?_
    (Lambda_of_unitary ht h.continuation)
  · simpa [hh] using h.tempered.growth.translate (-(w/2))
  · intro a hm
    refine ⟨ha a hm, ?_⟩
    have := h.tempered.shifts_nonneg ((w:ℂ)/2 + a)
      (by rw [← ht, shifts_translate]; exact Multiset.mem_map_of_mem _ hm)
    simp at this
    linarith
  · rw [← hh, h.continuation.L_translate]

end OAI.NumberTheory.Langlands.EulerData

/-!
## Analytic input from parameter RH
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}

structure ParameterLaw (P : Param (ZF K e)) : Prop where
  central : EulerData.CentralDivisor P.locFamily.euler ((1 : Param (ZF K e)).homDim P)
  fe : ∃ ε : ℂˣ, ‖(ε:ℂ)‖ = 1 ∧
    P.locFamily.euler.completedCentered = MerUnits.const ε *
      P.dual.locFamily.euler.completedCentered.reflect 1

variable (K) in
class ParameterRH : Prop where
  twist : ∀ {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    (P : Param (ZF K e)) (s : ℂ),
    (P.twist s).locFamily.euler = P.locFamily.euler.translate s
  law : ∀ {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    (P : Param (ZF K e)), P.Unitary → P.TimeTrivial → ParameterLaw P

section normalized

variable [PeriodRings] [LocalWDData] {p : ℕ} [Fact p.Prime]

structure UnitaryImage (X : FRep (QpBar p) (AbsGal F))
    (ι : QpBar p ≃+* ℂ) (w : ℤ) (P : Param (ZF K e)) : Prop where
  translate : (X.pureData ι w).translate (w/2) = P.locFamily.euler
  rank : ((1 : Param (ZF K e)).homDim P) = X.tateRank w
  law : ParameterLaw P

variable {X Y : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}
  {w u : ℤ} {P : Param (ZF K e)}

theorem UnitaryImage.pure (h : UnitaryImage X ι w P) :
    EulerData.PureLaw (X.pureData ι w) w (X.tateRank w) := by
  rw [← h.rank]
  exact EulerData.PureLaw.of_central h.law.central (X.pureData_shifts_im ι) h.translate

theorem UnitaryImage.lambda (h : UnitaryImage X ι w P) :
    (X.pureData ι w).Lambda w =
      P.locFamily.euler.completedCentered.translate (-(w/2)) :=
  EulerData.Lambda_of_unitary h.translate h.law.central.continuation

theorem UnitaryImage.fe (h : UnitaryImage X ι w P) (g : UnitaryImage Y ι u P.dual)
    {t : ℂ} (ht : 1 - -(w/2) = t + -(u/2)) :
    ∃ ε : ℂˣ, ‖(ε:ℂ)‖ = 1 ∧
      (X.pureData ι w).Lambda w = MerUnits.const ε * ((Y.pureData ι u).Lambda u).reflect t := by
  rw [h.lambda, g.lambda]
  obtain ⟨_, a, b⟩ := h.law.fe
  exact ⟨_, a, MerUnits.shift_reflect b ht⟩

end normalized

end OAI.NumberTheory.Langlands.GaloisReciprocity
