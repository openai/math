module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Deck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Net

/-!
# Nets descend through discrete quotients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Large

open Sites CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}

set_option backward.isDefEq.respectTransparency.types false in
theorem HasNet.quot {K : Type} [Group K] (S : Deck D K) (net : HasNet D) :
    HasNet S.quot := by
  obtain ⟨w⟩ := net
  -- Add edges that let us change tag by postcomposition.
  let v (g : K) := S.shift g w.C ≫ S.incl.map (w.r _)
  let edge : w.I ⊕ K → Edge (S.incl.obj w.C) :=
    Sum.elim (fun i => (w.edge i).map S.incl) (fun g => ⟨_, 𝟙 _, v g⟩)
  refine ⟨⟨S.incl.obj w.C, fun X => S.incl.map (w.r (S.up X)), _, edge, ?_⟩⟩
  intro L h X a b
  have key (f : S.incl.obj (S.up X) ⟶ S.incl.obj w.C) :
      L.R f (S.incl.map (w.r (S.up X))) := by
    have tag : S.tag (f ≫ v (S.tag f)⁻¹) = 1 := by simp [v]
    have ch : L.R (𝟙 _) (v (S.tag f)⁻¹) := h (.inr _)
    have ch' := L.res f ch
    rw [Category.comp_id] at ch'
    refine L.trans ch' ?_
    rw [← S.incl_ofTag _ tag]
    exact w.map_total S.incl L (fun i => h (.inl i)) _ _
  exact L.trans (key a) (L.symm (key b))

end OAI.NumberTheory.Langlands.FundamentalCurve.Large
