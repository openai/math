module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain
public import OAI.NumberTheory.Langlands.DG.Graph.Ride

/-!
# Soundness of evaluation on shot composites

Auxiliary relation can have extra arrows. `Voice`: seeds are realized
so equal shots speak alike.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge
open DG

variable {I D : Type} [AddCommGroup D] {M : Machine I}
  {p : D → Prop} {C : Ac} (H : Hedge M)
open scoped Ac

inductive Spoke (k : (H.grove.seeds p).Trace C) : {x y : (H.grove.seeds p).Obj} →
    Mor (k.obj x) (k.obj y) → Shoot M x.1.1 y.1.1 → Prop
  | edge {x y} (e : (H.grove.seeds p).edge x y) :
      Spoke k (k.say e) (H.grove.shoot p e)
  | id (x) : @Spoke k x x (aid _) (Shoot.id _ _)
  | seq {x y z f g a b} :
      @Spoke k x y f a → @Spoke k y z g b →
      Spoke k (f ≫ₐ g) (a.seq b)

def Voice (k : (H.grove.seeds p).Trace C) : Prop :=
  ∀ ⦃x y f g a b⦄, H.Spoke k (x:=x) (y:=y) f a → H.Spoke k (x:=x) (y:=y) g b →
    a.Same H.st.U b → f = g

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge
