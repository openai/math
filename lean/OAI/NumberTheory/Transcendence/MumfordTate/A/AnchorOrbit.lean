module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorSearch
public import OAI.NumberTheory.Transcendence.MumfordTate.E.ExpressionDefs
public import OAI.NumberTheory.Transcendence.Eff.Algebraic

/-! # Algorithmic input for Theorem E -/

@[expose] public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective.Anchor

open Deep MumfordTate Groups FiniteGal
open scoped KZScope PeriodScope

namespace Extractor

variable {n : Type} (e : Extractor n) (K : IntermediateField ℚ ℂ)

abbrev tensorRep :=
  e.expr.eval.comp (e.anchor.et K)

variable {e K} [DecidableEq n] [Fintype n] {pp : PP} {X : Sys K n}
    [Cell.EtActionFacts]

lemma Ok.rho (h : e.Ok pp X) (p σ) :
    (X.rho p σ).val = e.left.map (algebraMap ℚ ℂ) *
      (realize (e.tensorRep K) p σ).val * e.right.map (algebraMap ℚ ℂ) := by
  have ht := h _ _ (X.T_mem_joint _ (.et p σ))
  rw [← RSys.rho, ← RSys.rho, e.anchor.realizes, realize_apply,
    ← TensorExpr.map_eval] at ht
  exact ht

lemma Ok.extract (h : e.Ok pp X) {m : Type} [DecidableEq m] [Fintype m]
    {ρ : GK K →* GL m ZHat} {A B} (hρ : E.SysExtract X ρ A B) :
    E.Extract ρ (e.tensorRep K) (A * e.left) (e.right * B) := by
  intro σ p
  rw [hρ, h.rho, Matrix.map_mul, Matrix.map_mul]
  simp only [Matrix.mul_assoc]

end Extractor

variable [FiniteGamma]

lemma tensorGalData : Can (
    ALL (n : Type) [ERep n], ALL K,
    INPUT e : Extractor n, galData (e.tensorRep K)) := by
  eff_intro' n K e k
  eff_apply cylinder.map (GK K) Subtype.val
    (fun σ => getE (GeneralLinearGroup.map (ZHat.mod k) (e.anchor.et K σ)))
  · eff_apply FiniteGamma.plus _ _ _ _ e.anchor.integral K k <;> eff
  eff_intro σ _
  rw [Extractor.tensorRep, MonoidHom.comp_apply, TensorExpr.map_eval]
  eff

lemma rhoData [Cell.EtActionFacts] [GQOrbit] [E.OracleToolkit] : Can (
    ENF K, EIX n, ALL (pp : PP) (X : Sys K n), INPUT e : Extractor n,
    ALL (_ : e.Ok pp X) (ρ : GK K →* GL n ZHat)
      (_ : ∀ p σ, X.rho p σ = realize ρ p σ), E.rhoData ρ) := by
  eff_intro' K n pp X e h ρ hρ
  have hx : E.Extract ρ (e.tensorRep K) e.left e.right := by
    intro σ p
    rw [← hρ, h.rho]
  eff_apply E.OracleToolkit.extract _ _ _ _ _ _ _ hx
  · eff
  · eff
  · eff
  · eff
  eff_apply FiniteGal.rhoData
  · eff
  · eff
  · eff_apply tensorGalData; eff

/-- Supply E from period data. -/
theorem algorithmE [Cell.EtActionFacts] [Toolkit] [CellOrbitOracle] [E.EffectiveOfData]
    (pp : PP) [Rich pp] : E.EFromPeriod (Geometric pp) := by
  apply sysReduction
  eff_intro' K n X hX m A B ρ hρ
  eff_obtain e he := (can_extractor pp) K n X hX
  · eff
  · eff
  · eff
  eff_have : E.InputData (e.anchor.et K)
  · eff_apply etPlus_input _ _ _ _ e.anchor.integral <;> eff
  eff_apply E.EffectiveOfData.onExtract _ _ (e.anchor.et K)
    m e.expr _ _ ρ (he.extract hρ)
  all_goals eff

end OAI.NumberTheory.Transcendence.Effective.Anchor
