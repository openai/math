module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Climate
public import OAI.NumberTheory.Langlands.WallPolicy

/-!
# Small invariant modifications inside a bunker
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P : Layer S}

open Shape

lemma Reframe.Equivariant.cart_of_level
    {X Y : Space R.k} {l m : ℕ∞} {q : X ⟶ S.inputs} {r : Y ⟶ S.inputs}
    {A : Reframe l q} {B : Reframe m r} {f : X ⟶ Y}
    (a : A.Equivariant B f) (e : l = m) :
    a.map.Cart := by
  subst m
  refine isPullback_of_app a.map.square_src ?_ ?_
  · intro _ x y h k
    refine Reframe.Arrow.ext k ?_
    have u : Actor.lower a.le x.actor = Actor.lower a.le y.actor :=
      congrArg Reframe.Arrow.actor h
    rwa [Actor.lower_refl, Actor.lower_refl] at u
  · intro _ x y e
    refine ⟨⟨y, x.actor, ?_⟩, Reframe.Arrow.ext e.symm (Actor.lower_refl _), rfl⟩
    rw [← a.inputs, ← e]
    exact x.fits

lemma Special.Map.cart_of_level {X : Special O} {Y : Special P} {f : O.Map P}
    (a : Map f X Y) (e : O.level = P.level) :
    a.gdMap.Cart := a.equivariant.cart_of_level (by rw [e])

namespace Bunker
variable (B : Bunker S)

/-- The given lift (e.g. a modification) at stage `i` is realized
by a farm map within the bunker at the same level. -/
def Grows (i : B.I) (Y : (B.M i).job.Lift) : Prop :=
  ∃ (j : B.I) (f : (B.M j).Map (B.M i)) (u : (B.M j).space ≅ Y.space),
    f.transplant ∈ B.moves i j ∧ (B.O j).level = (B.O i).level ∧
    u.hom ≫ Y.map = f.map

/-- Input for the refinement operations in a bunker policy. -/
structure Harvest : Prop where
  climate (i) : (B.M i).Climate
  control (i) : Control (B.M i).Test (B.Grows i)

end Bunker

namespace Crewed

class HarvestAPI (S : Shape R) : Prop where
  policy {B : Bunker S} :
    B.Harvest → B.Filtered → (∀ i, 0 < B.depth i) →
    (∀ i, (B.M i).Day B.dim) →
    (∀ ⦃i j f⦄, f ∈ B.moves i j → f.Transfer (B.depth i) (B.depth j)) →
    B.Policy

end Crewed

alias Bunker.Harvest.policy := HarvestAPI.policy

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
