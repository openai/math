module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Increment
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Atlas
public import OAI.NumberTheory.Langlands.AG.SpaceBase

/-! Coordinates of the matrix atlas. -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG

namespace Ground

variable (G : Ground)

/-- Perfect affine space in core coordinates. -/
def meadow (ι : Type) : Space G.k where
  obj A := ι → G.Coord A
  map f v := (core.map G.p f).hom.toRingHom ∘ v
  map_id _ := by rw [core.map_id]; rfl
  map_comp _ _ _ := by rw [core.map_comp]; rfl

namespace meadow

variable {G} {ι κ : Type}

def reindex (g : κ → ι) : G.meadow ι ⟶ G.meadow κ :=
  ⟨fun v => v ∘ g, fun _ _ => rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
def reindexIso (g : ι ≃ κ) : G.meadow ι ≅ G.meadow κ where
  hom := reindex g.symm
  inv := reindex g
  hom_inv_id := by
    ext A v
    show (v ∘ g.symm) ∘ g = v
    funext i
    simp
  inv_hom_id := by
    ext A v
    show (v ∘ g) ∘ g.symm = v
    funext i
    simp

end meadow
end Ground


namespace Shape

open Increment

variable {R : Roster} {S : Shape R}

local instance {l : ℕ∞} {A : R.Alg} : Group (S.atlas l A) := inferInstanceAs (Group (S.Matrices _))

def shove {l : ℕ∞} (x : S.atlas l (baseAlg R.k)) : S.atlas l ⟶ S.atlas l where
  app := fun {A} y => ((S.atlas l).map (fromBase A) x) * y
  naturality := by
    intro A B f y
    change _ * _ = Matrices.map _ (_ * _)
    erw [map_mul]
    congr 1
    refine Eq.trans ?_ ((S.atlas l).map_comp (fromBase A) f x)
    rw [fromBase_comp]

def shoveIso {l : ℕ∞} (x : S.atlas l (baseAlg R.k)) : S.atlas l ≅ S.atlas l where
  hom := shove x
  inv := shove x⁻¹
  hom_inv_id := by
    ext A y
    change Matrices.map _ (x⁻¹) * (_ * _) = _
    erw [map_inv]
    exact inv_mul_cancel_left _ _
  inv_hom_id := by
    ext A y
    change _ * (Matrices.map _ (x⁻¹) * _) = _
    erw [map_inv]
    exact mul_inv_cancel_left _ _

variable (S) (l : ℕ) [NeZero l]

/-- Identity-centered. -/
def reed : S.atlas l ⟶ R.meadow (S.Full l) where
  app := decode
  naturality _ x := decode_map _ x

variable {S l}

/-- Centered-increment coordinate chart. -/
def reeds (x : S.atlas l (baseAlg R.k)) : S.atlas l ⟶ R.meadow (S.Full l) :=
  (shoveIso x).inv ≫ S.reed l

lemma reed_range {A : R.Alg} (v : R.meadow (S.Full l) A) :
    (∃ y, (S.reed l).app y = v) ↔ Good v :=
  ⟨by rintro ⟨y,rfl⟩; exact good_decode y, fun h => ⟨turn ⟨_,h⟩,decode_turn _⟩⟩

lemma reed_injective {A : R.Alg} : Function.Injective ((S.reed l).app (A := A)) := by
  intro x y h
  exact (turn_decode x).symm.trans ((congrArg turn (Subtype.ext h)).trans (turn_decode y))

/-- Wing-coordinate projection on the raw atlas. -/
def wing (x : S.atlas l (baseAlg R.k)) : S.atlas l ⟶ R.meadow (S.Wing l) :=
  reeds x ≫ Ground.meadow.reindex Subtype.val

/-- Display-coordinate projection on the raw atlas. -/
def rung (x : S.atlas l (baseAlg R.k)) : S.atlas l ⟶ R.meadow S.Rung :=
  reeds x ≫ Ground.meadow.reindex (fun i => (i.1,0))

lemma reeds_center (x : S.atlas l (baseAlg R.k)) :
    (reeds x).app x = fun _ => 0 := by
  have h : (shoveIso x).inv.app x = (1 : S.atlas l (baseAlg R.k)) := by
    change (S.atlas l).map (fromBase _) (x⁻¹) * x = _
    rw [fromBase_baseAlg,Space.map_id,inv_mul_cancel]
  rw [reeds,Space.comp_app,h]
  change decode 1 = _
  have eq : turn ⟨0,good_zero⟩ = (1 : S.atlas l (baseAlg R.k)) := by
    rw [turn,roll_zero,map_one]; rfl
  exact (congrArg decode eq.symm).trans (decode_turn _)

end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
