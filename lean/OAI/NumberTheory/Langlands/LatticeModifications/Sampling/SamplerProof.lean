module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.HarvestSampler
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.AtriumSetup
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Exchange
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Heard

/-! # Sampling theorem from Exchange -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall Filter _root_.Topology

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {T : Trait S}
    {F : FieldOver R.toGround} {D : Setting R}
    {M : Model O T} {r : Reading D O} {N : Precision S}
    {d : ℕ} {s : M.deck.special.gd.Pixel} {H : Hasse s d}
    {Z : Set (M.deck.space F.ring)}

lemma CutSetup.selects [ChartDimAPI R.k] [MeadowQP R.toGround] [LandAPI S]
    (u : CutSetup r N H Z) (v : M.deck.Valid) :
    M.deck.Selects s := by
  have sp := (v.firm (show d = _ by simp [u.dim])).sp
  exact ⟨u.union,(PQPProper.of_closedImm (s.space_charted sp) sp (s.closed_inc sp)).comp
    (u.valid.proper.base M.deck.cart)⟩

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k]

theorem harvestSampler_of [ChartDimAPI R.k] [MeadowQP R.toGround] [LandAPI S]
    [BillingAPI R] [Exchange R] [Deck.PlayAPI R]
    (box : Scene.BoxChordAPI)
    (u : CutSetup r N H Z) (v : M.deck.Valid)
    (P : M.deck.Spar)
    (model : ∀ (C : Scene S F) (ct : M.deck.Activation r C),
      Tuned ct N → (World.plain C).Compatible ct P ∧ ∃ cr : M.deck.Crest ct, cr.Correct P ∧ Total cr) :
    ∃ k : Ledger H r, HarvestSampling N Z k := by
  have dim : d = Nat.card S.Rung + Nat.card Empty := by simp [u.dim]
  have sel := u.selects v
  have still : StillCenter s := fun _ _ i => i.elim
  have a := atrium (v.firm dim) sel u.level u.cuts (u.vanishing.welcome u.level)
  obtain ⟨K⟩ := BillingAPI.supply r u.level v sel still dim u.cuts
  have sell (t : unitBall F.K) (ht : 0 < -Real.log ‖t‖) (C₀ : Scene S F)
      (ξ : ℝ) (px : 0 < ξ) (ε : ℝ) (pe : 0 < ε) :
      ∃ b e B, 0 < b ∧ b < e ∧
        ∀ᶠ j in 𝓝[>] 0, ∀ (C : Scene S F) (ct : M.deck.Activation r C),
          Tuned ct N → ‖ct.t - t‖ ≤ Real.exp (-B) → C₀.TagsNear C B →
            K.HasList Z ct ξ ε b e j := by
    obtain ⟨b,e,B,pb,le,sold⟩ := Exchange.scale K P a u.rings still u.tube t ht C₀
      (Deck.PlayAPI.unique v r ht) _ (half_pos px) ε pe
    refine ⟨b,e,B,pb,le,?_⟩
    filter_upwards [sold] with j hj C ct tune close tags
    obtain ⟨compat,cr,correct,total⟩ := model C ct tune
    obtain ⟨_,L,-,cost,served⟩ := hj C ct cr correct compat close tags
    exact ⟨L,fun wt nn => (heard box compat total d wt _).works px pb le
      (cost _ _ ⟨nn,rfl⟩) served⟩
  refine ⟨K.toLedger,?_,sell⟩
  intro C ct tune ξ px ε pe
  obtain ⟨b,e,_,pb,le,f⟩ := sell ct.t ct.pos C ξ px ε pe
  exact ⟨b,e,pb,le,f.mono fun _ h =>
    h _ _ tune (by rw [sub_self,norm_zero]; positivity) (.refl _ _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
