module

public import OAI.NumberTheory.Langlands.SGFun.SGSquares
import OAI.NumberTheory.Langlands.GA.SGShuffle

/-!
# Square replication functor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped SG

namespace GA
variable {G : SG}

lemma mix4_naturality {X X' Y Y' Z Z' W W' : G} (x : GA X X') (y : GA Y Y')
    (z : GA Z Z') (w : GA W W') :
    (x ⊗₉ y) ⊗₉ z ⊗₉ w ≫₉ mix4 _ _ _ _ = mix4 _ _ _ _ ≫₉ (x ⊗₉ z) ⊗₉ y ⊗₉ w := by
  simpa [SGFun.Align, SGFun.graft, SGFun.id] using
    ((SGFun.id G).align_mix4 (X := X') (Y := Y') (Z := Z') (W := W') x y z w).symm

lemma mix4_mix4_seq (X Y Z W : G) :
    mix4 X Y Z W ≫₉ mix4 X Z Y W = id _ := shuffle_shuffle ..

open Route

local infixr:80 " » " => Route.seq
local infixr:81 " ⊠ " => Route.tensor

lemma mix4_rep_assoc (X Y Z : G) :
    mix4 X X Y Y ⊗₉ id _ ≫₉ mix4 _ _ _ _ ≫₉ assoc X Y Z ⊗₉ assoc X Y Z =
      assoc _ _ _ ≫₉ id _ ⊗₉ mix4 Y Y Z Z ≫₉ mix4 _ _ _ _ :=
  check
    (s (.leaf X) (.leaf X) (.leaf Y) (.leaf Y) ⊠ i _ »
      s _ _ (.leaf Z) (.leaf Z) » a _ _ _ ⊠ a _ _ _)
    (a _ _ _ » i _ ⊠ s _ _ _ _ » s _ _ _ _)
    (by rintro (((_|_)|(_|_))|(_|_)) <;> rfl)

lemma mix4_rep_braid (X Y : G) :
    mix4 X X Y Y ≫₉ braid X Y ⊗₉ braid X Y = braid _ _ ≫₉ mix4 _ _ _ _ :=
  check (s (.leaf X) (.leaf X) (.leaf Y) (.leaf Y) » b _ _ ⊠ b _ _)
    (b _ _ » s _ _ _ _) (by rintro ((_|_)|(_|_)) <;> rfl)

lemma mix4_rep_l (X : G) :
    (lUnit G.one).inv ⊗₉ id _ ≫₉ mix4 _ _ _ _ ≫₉ lUnit X ⊗₉ lUnit X = lUnit _ :=
  check ((l .one).inv ⊠ i _ » s _ _ (.leaf X) (.leaf X) » l _ ⊠ l _) (l _)
    (by rintro (_|(_|_)) <;> first | rfl | contradiction)

lemma mix4_rep_r (X : G) :
    id _ ⊗₉ (lUnit G.one).inv ≫₉ mix4 _ _ _ _ ≫₉ rUnit X ⊗₉ rUnit X = rUnit _ :=
  check (i _ ⊠ (l .one).inv » s (.leaf X) (.leaf X) _ _ » r _ ⊠ r _) (r _)
    (by rintro ((_|_)|_) <;> first | rfl | contradiction)

end GA

@[instance_reducible]
def SG.replicateSq (G : SG) : SGFun G G where
  obj X := X ⋄₉ X
  map f := f ⊗₉ f
  map_id X := GA.tensor_id X X
  map_seq f g := GA.tensor_seq f g f g
  mul X Y := GA.mix4 X X Y Y
  unit := (GA.lUnit G.one).inv
  mul_nat f g := GA.mix4_naturality f f g g
  assoc := GA.mix4_rep_assoc
  braid := GA.mix4_rep_braid
  lunit := GA.mix4_rep_l
  runit := GA.mix4_rep_r

end OAI.NumberTheory.Langlands
