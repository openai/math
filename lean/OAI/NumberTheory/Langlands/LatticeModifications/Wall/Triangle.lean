module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AxlePlumb

/-!
# Triangular draw, based at the same point

Separate out the two lanes from a joint-rung array. Use the
second for a displacement based at the first lane.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Triangle

open AG Space Shape _root_.CategoryTheory

variable {R : Roster} (S : Shape R)

def lane (l : ℕ∞) (c : Bool) : S.duo.atlas l ⟶ S.atlas l where
  app x i := x (c,i)
  naturality _ _ := rfl

def reindex : Bool × S.Rung ≃ S.duo.Rung where
  toFun
    | (c,⟨⟨.inl ⟨i,p⟩,a⟩,h⟩) => ⟨⟨.inl ⟨(c,i),p⟩,a⟩,h⟩
    | (c,⟨⟨.inr i,a⟩,h⟩) => ⟨⟨.inr (c,i),a⟩,h⟩
  invFun
    | ⟨⟨.inl ⟨(c,i),p⟩,a⟩,h⟩ => (c,⟨⟨.inl ⟨i,p⟩,a⟩,h⟩)
    | ⟨⟨.inr (c,i),a⟩,h⟩ => (c,⟨⟨.inr i,a⟩,h⟩)
  left_inv := by rintro ⟨_,⟨⟨(_|_),_⟩,_⟩⟩ <;> rfl
  right_inv := by rintro ⟨⟨(_|_),_⟩,_⟩ <;> rfl

def half (c : Bool) : R.meadow S.duo.Rung ⟶ R.meadow S.Rung where
  app z j := z (reindex S (c,j))
  naturality _ _ := rfl

variable {A : R.Alg}

lemma ext_halves {x y : R.meadow S.duo.Rung A} (h : ∀ c, (half S c).app x = (half S c).app y) :
    x = y := by
  funext i
  obtain ⟨⟨c,j⟩,rfl⟩ := (reindex S).surjective i
  exact congrFun (h c) j

def zip (x y : R.meadow S.Rung A) : R.meadow S.duo.Rung A :=
  fun j => cond (reindex S |>.symm j).1 y x (reindex S |>.symm j).2

lemma half_zip (x y : R.meadow S.Rung A) (c) :
    (half S c).app (zip S x y) = cond c y x := by
  funext j
  change cond _ y x _ = _
  rw [Equiv.symm_apply_apply]

variable {S} (b : Badge S R.home)

local instance {l} : Group (S.atlas l A) := inferInstanceAs (Group (S.Matrices _))

def mix (l : ℕ∞) :
    S.atlas l ×ₛ S.atlas l ⟶ S.duo.atlas l where
  app p
    | (false,i) => p.1 i
    | (true,i) => (show S.Matrices _ from p.1) i * p.2 i
  naturality f p := by
    funext ⟨c,i⟩
    cases c
    · rfl
    change (((S.atlas l).map f p.1) i * ((S.atlas l).map f p.2) i) = _
    exact congrFun (map_mul (Matrices.map (R.jetMap _ f)) p.1 p.2).symm i

def draw : R.meadow S.duo.Rung ⟶ S.duo.atlas ⊤ :=
  prod.lift (half S false ≫ b.plumb) (half S true ≫ S.reedRise ⊤) ≫ mix _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Triangle
