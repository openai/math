module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clone

/-!
# Inclusions without revisions

The graph map of the inclusion is literal on grains and shoots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open DG

variable {I : Type} {M : Machine I}

theorem Shoot.cloneUnchanged {a b} (f : Shoot M a b) : f.clone M.R = f :=
  funext fun i => (Car.Twin.refl (f.val i)).clone_eq

namespace Hedge.Includes

variable {G H : Hedge M} (h : G.Includes (R := M.R) H)
include h

theorem literallyLegal {a b} (ha : G.Grown a) (hb : G.Grown b) {f}
    (hf : G.Legal (a := a) (b := b) f) : H.Legal f :=
  f.cloneUnchanged ▸ h.legal ha hb hf

def literal : G.grove.graph.Map H.grove.graph where
  obj x := ⟨x.val,h.grown x.property⟩
  map {x y} e := ⟨e.shoot,h.literallyLegal x.property y.property e.legal⟩

theorem graph_literal : h.graph = h.literal := by
  unfold graph literal
  congr 1
  funext x y e
  exact congrArrow e.shoot.cloneUnchanged
where
  congrArrow {a b} {f g : Shoot M a b}
      {hf : H.Legal f} {hg : H.Legal g}
      (h : f = g) : Arrow.mk f hf = Arrow.mk g hg := by
    subst g
    rfl

variable {D : Type} [AddCommGroup D] (eff : D → Prop)

omit h in
theorem literallyRefl (h : G.Includes (R := M.R) G) : h.seeds eff = .id _ := by
  unfold seeds
  rw [graph_literal]
  exact Graph.Map.box_id ..

theorem literallyTrans {K : Hedge M} (i : H.Includes (R := M.R) K)
    (j : G.Includes (R := M.R) K) :
    (h.seeds eff).comp (i.seeds eff) = j.seeds eff := by
  unfold seeds
  rw [Graph.Map.box_comp, graph_literal, graph_literal, graph_literal]
  rfl

end Hedge.Includes
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
