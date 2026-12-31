module

public import OAI.NumberTheory.Langlands.Carmine

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace TipData
open Exchange

variable {n : ℕ} {E : Type} (a : TipData n E)
    {A B : Type} [CommRing A] [CommRing B]

def squareTone (d : Square n E A) (γ : A) : MatFamily n E A :=
  if a.y.down then d.K' a.x γ else d.K a.x γ

def speck (d : Square n E A) (γ : A) : A :=
  a.squareTone d γ a.y.factor a.y.zeroIdx a.y.zeroIdx

lemma speck_map (d : Square n E A) (γ : A) (f : A →+* B) :
    a.speck (d.map f) (f γ) = f (a.speck d γ) := by
  have : a.squareTone (d.map f) (f γ) = MatFamily.map f (a.squareTone d γ) := by
    unfold squareTone
    split <;>
      simp only [Square.K',Square.K,Square.map,map_mul,Step.map_shrink,
        ← map_inv,Gauge.matrix_map]
  unfold speck
  rw [this]; rfl

end TipData

namespace Wall.Shape.Rattle
open AG

variable {R : Roster} {S : Shape R} (r : S.Rattle)
    {i : R.I} {a : TipData R.n R.E} (h : (r.tip i).info = some a)
    {A B : R.Alg}

lemma acrylic_speck (x : S.atlas 1 A) (y : r.dst.atlas 1 A) :
    r.acrylic h x y = a.speck ((r.square h x y).map (R.res₁ A)) 0 := rfl

lemma acrylic_natural (x : S.atlas 1 A) (y : r.dst.atlas 1 A) (φ : A ⟶ B) :
    φ.hom (r.acrylic h x y) =
      r.acrylic h ((S.atlas 1).map φ x) ((r.dst.atlas 1).map φ y) := by
  rw [acrylic_speck,acrylic_speck,square_map]
  change φ.hom.toRingHom _ =
    a.speck ((r.square h x y).map ((R.res₁ B).comp (R.jetMap 1 φ))) 0
  rw [←R.map_res₁, ←a.speck_map,map_zero]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
