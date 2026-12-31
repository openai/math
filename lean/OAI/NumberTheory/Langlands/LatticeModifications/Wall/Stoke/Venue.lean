module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refine

/-!
# Pulling a special stage to a higher layer
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke

open AG CategoryTheory Space
variable {R : Roster} {S : Shape R} {O P : Layer S}

def venue (f : P.Map O) (X : Special O) : Special P :=
  X.pull f.sp_equivariant

def proj (f : P.Map O) (X : Special O) : Special.Map f (venue f X) X where
  map := X.pullMap _
  over := X.pull_comm _
  equivariant := X.pull_equivariant _

variable {f : P.Map O} {X : Special O} {Z : Special P}

def enter (a : Special.Map f Z X) : Special.Map (.refl P) Z (venue f X) where
  map := pb.lift _ _ a.over
  over := rfl
  equivariant := Reframe.equivariant_mk (fun _ => Z.equivariant.inputs _)
    (fun _ _ _ => Subtype.ext (Prod.ext (a.equivariant.action ..) (Z.equivariant.act ..)))

lemma enter_proj (a : Special.Map f Z X) :
    (enter a).map ≫ (proj f X).map = a.map :=
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke
