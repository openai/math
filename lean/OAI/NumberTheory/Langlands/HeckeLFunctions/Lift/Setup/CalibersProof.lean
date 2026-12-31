module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.CaliperCompare
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Markings.MarkingsDense
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.GlobalDense

/-! Caliper comparison proof. -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms

variable {k : Type} [Field k] [HaveComponent k]

private lemma across {C D E : Display k} [IsSite C] [IsSite E]
    {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
    {Q : Type} [AddCommGroup Q] [Module ℝ Q] [Lattice Q]
    {L : Orders D P} {L' : Orders E Q} {M : Markings D} {M' : Markings E}
    {F : DisplayMap C D} {G : DisplayMap C E} [IsDense G]
    {φ : P →ₗ[ℝ] Q}
    (a : (L.restrict F).Comparable (L'.restrict G) (.id C) φ) (e : ℕ ↪ ℕ)
    (m : ∀ i, (M (e i)).restrict F ≤ (M' i).restrict G)
    (X) :
    ((L.setup M.approvals).dec (F.obj X)).Hom ((L'.setup M'.approvals).dec (G.obj X)) (𝟙 _) where
  denom {x} hx := by
    change x ∈ L.denom (F.obj X) at hx
    change x ∈ L'.denom (G.obj X)
    rw [← L.restrict_denom] at hx
    rw [← L'.restrict_denom]
    exact a.denom (X := X) hx
  trust f u := fun h =>
    TrustedBy.select h (fun _ hc => ⟨e, Markings.transfer G F e m hc⟩)
  unitBills := id

variable [Points k] [HaveOmega k]

public lemma HaveCalipers.proved : HaveCalipers k where
  get e g g' a b m := by
    apply caliper_of _ _ _ a
    apply Deco.Family.restrict_eq_of_dec
    intro X
    apply Deco.Hom.antisymm
    · apply across a e.symm.toEmbedding _ X
      intro i
      simpa using (m (e.symm i)).le
    · exact across b e.toEmbedding (fun i => (m i).ge) X

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
