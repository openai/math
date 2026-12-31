module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Toll
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
public import OAI.NumberTheory.Langlands.EulerBridge

/-! # Prime statistics of an isobar -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

open PNT _root_.Filter

open _root_.NumberField GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]

structure Statistic (P : ParamFamily.Actual F) : Prop extends AtOne P.euler where
  unram : P.AlmostUnramified
  conductor_finite : (Function.support (fun v ↦ (P.finite v).artin)).Finite
  conductor : P.euler.conductor = |(discr F : ℝ)| ^ P.dim *
    ∏ᶠ v : FinPlace F, (v.q : ℝ) ^ (P.finite v).artin

lemma statistic [_root_.OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra] [Spine] [EulerPNT]
    {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] (I : Isobar F) :
    Statistic I.params := by
  let e : ClosureHom ℚ F := .of (algebraMap _ _)
  let P := I.globalParam T.K e
  rw [ParamCorr.params T.K e]
  have ht : AtOne P.locFamily.euler := by
    rw [← P.fullEuler_eq_locFamily]
    exact (toll T (I.coeff T.K e)).atOne
  have hu : P.locFamily.AlmostUnramified := LocSM1.unram P
  exact ⟨ht, hu, ParamFamily.EulerTheory.eulerLaws.finite_support_artin hu,
    ParamFamily.EulerTheory.eulerLaws.conductor_eq hu⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

