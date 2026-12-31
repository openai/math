module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Island

/-! The two readings agree as enhanced rows. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Limits Supply PIT Emission Cuisine DG Rees

section
variable {A M : Type} [SmallCategory A] [Preadditive A] [Linear ℚ A]
    {D C : DGCat.{0}}
    (r : Aisle A) (a : Nick M (cpx A) (r.K ⤇ D))
variable [Stable D] [MoritaLaw]
attribute [local irreducible] Rees.Aisle.glance

lemma panel_iso (b : Nick M (cpx A) (r.K ⤇ D)) (hr : r.Valid)
    (i : Nonempty (panel r a ≅ panel r b)) (q : Mute (panel r a).obj) :
    Nonempty (a ≅ b) :=
  row_iso hr.quietFF i.some q

end

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Trolley h M}
    {D : Stand.Gleaner x U m} {q : Tint t} {n : XNick h M}
    {y : YNick h M}

namespace Relay

variable (d : Relay t D) (c : Clear t)
    (s : StampX q n) (u : StampY t y)

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj tw
  Rees.Aisle.glance panel seedPanel
  seeY Row.mapHom Junction.span

include d c s u

lemma harmony :
    Nonempty (panel (sill t) y ⋙ Row.mapF (seeY h D q.1) ≅ portico t D n) := by
  refine ⟨NatIso.ofComponents (fun a : Gilt t => d.junction.some.span s (u.letY a)) ?_⟩
  intro a b f
  rcases split c.hinge f with hx | ⟨g, rfl⟩
  · have : (seeY h D q.1).Additive := by rw [← seeEnh_h]; infer_instance
    unfold portico
    have hz : (panel (sill t) y ⋙ Row.mapF (seeY h D q.1)).map f = 0 := by
      rw [Functor.comp_map, (panel_bi (sill t) y).zero_of_s _ hx, Functor.map_zero]
    rw [hz, zero_comp,
      (panel_bi (sill t) _).zero_of_s _ hx, comp_zero]
  · exact d.junction.some.spans s d _ (u.move g)

lemma united [MoritaLaw] :
    Nonempty (y.post ((seeEnh h D q.1).post (sill t).K) ≅ n.post (lookX h D)) := by
  refine panel_iso (sill t) _ _ c.sill ?_ ?_
  · rw [panel_post, seeEnh_h]
    exact d.harmony c s u
  · rw [panel_post, seeEnh_h]
    exact fun a b => d.quietSeen (u.letY a) (u.letY b) q

end Relay

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
