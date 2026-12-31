module

public import OAI.NumberTheory.Langlands.BlochKato.CentralParam
public import OAI.NumberTheory.Langlands.CoreReciprocity
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.X
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.GaloisReciprocity.ReciprocityProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure

/-! Compatibility of the P9 central row with P6 and P8 correspondences. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open BlochKato GaloisReciprocity GlobalLanglandsGroup

open scoped Period.Canonical LocalWD.Canonical

attribute [local instance] spine reciprocitySpine

theorem centralParam_cusp {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p n : ℕ} [Fact p.Prime] [NeZero n] {ι : QpBar p ≃+* ℂ}
    {X : FRep (QpBar p) (AbsGal F)} {σ : RealCusp F n}
    (hw : X.HasWeight ι (-1)) (hm : Reciprocal ι X σ) :
    σ.exponent = 1/2 ∧
      (centralParam T.K e ι X).rep.Iso (xRep T.K e σ.π).rep ∧
      (centralParam T.K e ι X).dual.rep.Iso (xRep T.K e σ.π.dual).rep := by
  have hs := (reciprocal_iff T.K e _).mp hm
  have hw' := (hs.hasWeight_iff _).mpr hw
  unfold Param.HasWeight at hw'
  push_cast at hw'
  have he : σ.exponent = 1/2 := by
    have : σ.exponent + (-1/2) = 0 := by
      rw [← RealCuspCorr.unitary (K := T.K) e]
      push_cast
      exact hw'
    linarith
  have hr : centralParam T.K e ι X = (xRep T.K e σ.π).toParam := by
    rw [centralParam, hs.aut_eq, RealCusp.coeff, Param.twist_twist,
      show (σ.exponent : ℂ) + -1/2 = 0 by rw [he]; push_cast; ring,
      Param.twist_zero, xRep, URep.Class.toParam_dual]
  have hd : xRep T.K e σ.π.dual = (xRep T.K e σ.π).dual := by
    unfold xRep
    rw [WeakCorr.dual]
  rw [hr, hd, ← URep.Class.toParam_dual]
  exact ⟨he, URep.Class.rep_toParam _, URep.Class.rep_toParam _⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
