module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refine

/-!
# Equivariant maps
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space CategoryTheory Shape

variable {R : Roster} {S : Shape R}

lemma Reframe.Equivariant.cancel
    {X Y Z : Space R.k} {m n : ℕ∞}
    {q : X ⟶ S.inputs} {r : Y ⟶ S.inputs} {s : Z ⟶ S.inputs}
    {P : Reframe m q} {Q : Reframe n r} {T : Reframe n s}
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : Q.Equivariant T g) (hinj : ∀ {A}, Function.Injective (g.app (A:=A)))
    (k : P.Equivariant T (f ≫ g)) : P.Equivariant Q f where
  le := k.le
  inputs x := (h.inputs _).symm.trans (k.inputs x)
  action a x _ := hinj ((k.action a x _).trans (h.act ..).symm)

variable {O P : Layer S} {T U : Trait S}

namespace Layer.Map

variable (f : O.Map P)

lemma equivariant_total_of
    (h : ∀ {A} (x : O.space A), U.input.app (P.t.app (f.map.app x)) =
      T.input.app (O.t.app x)) :
    (O.reframe T).Equivariant (P.reframe U) f.map where
  le := f.le
  inputs := h
  action _ x _ := (f.lift _ _ x _ (T.allowed _)).trans
    (P.lift_congr (h x).symm rfl rfl)

lemma equivariant_total (h : f.e = 1) :
    (O.reframe T).Equivariant (P.reframe T) f.map :=
  f.equivariant_total_of fun _ => by erw [f.t,h,Ground.ram_one]

end Layer.Map


namespace Model

variable {X : Model O T} {Y : Model P U}
variable (f : O.Map P) (u : X.space ⟶ Y.space)

lemma inj_spIncl (X : Model O T) {A} :
    Function.Injective (X.spIncl.app (A:=A)) := by
  intro x y h
  exact Subtype.ext (Prod.ext h (Subtype.ext (x.property.symm.trans
    ((congrArg X.map.app h).trans y.property))))

def toSp (ho : u ≫ Y.map = X.map ≫ f.map) : X.special.space ⟶ Y.special.space :=
  pb.lift (X.spIncl ≫ u) (X.special.map ≫ f.sp) (by
    rw [Category.assoc,ho,← Category.assoc]
    ext _ x : 2
    exact congrArg f.map.app x.property)

/-- Often one constructs the equivariant part first. -/
def Map.ofEquivariant (h : X.act.Equivariant Y.act u)
    (ho : u ≫ Y.map = X.map ≫ f.map) : Map X Y where
  layer := f
  map := u
  over := ho
  special :=
    ⟨toSp f u ho,rfl,Y.equivariant_spIncl.cancel
      (fun {_} => Y.inj_spIncl) (X.equivariant_spIncl.trans h)⟩
  comm := rfl

def toPlain (hf : f.e = 1) :
    X.Map (Stage.trivial (P.reframe T)) :=
  Map.ofEquivariant f _ (X.equivariant.trans (f.equivariant_total hf)) rfl

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
