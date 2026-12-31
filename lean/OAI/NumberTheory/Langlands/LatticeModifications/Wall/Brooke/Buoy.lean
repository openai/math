module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Load
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeCurrent

/-!
# Dimension and product notation
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

variable {R : Roster} {S : Shape R} [ChowBM R.k] [Biv (Space R.k)]

/-- Special dimension with payload. -/
abbrev D (O : Layer S) (P : Payload R.k) := O.fdim (S.dim + P.dim)

/-- The payload product in the layer. -/
abbrev Quay (O : Layer S) (P : Payload R.k) := O.space ×ₛ P.space

lemma root_d (S : Shape R) (l : ℕ) (P : Payload R.k) :
    S.overhead l + S.dim + P.dim =
      S.overhead l + ((S.dim + P.dim : ℕ) : ℤ) := by
  rw [Nat.cast_add,add_assoc]

lemma add_d (O : Layer S) (P : Payload R.k) :
    O.fdim S.dim + P.dim = D O P :=
  root_d ..

lemma add_dt (O : Layer S) (P : Payload R.k) :
    O.fdim S.dim + 1 + P.dim = D O P + 1 := by
  rw [add_right_comm,add_d]

lemma sub_d (O O' : Layer S) (P : Payload R.k) :
    D O P - D O' P = S.overhead O.level - S.overhead O'.level :=
  add_sub_add_right_eq_sub ..

lemma sub_dt (O O' : Layer S) (P : Payload R.k) :
    D O P + 1 - (D O' P + 1) = S.overhead O.level - S.overhead O'.level := by
  rw [add_sub_add_right_eq_sub,sub_d]

variable {X X' : Space R.k}

def cross (P : Payload R.k) (f : X' ⟶ X) : X' ×ₛ P.space ⟶ X ×ₛ P.space :=
  prod.lift (prod.fst .. ≫ f) (prod.snd ..)

lemma cross_pb (P : Payload R.k) (f : X' ⟶ X) :
    IsPullback (prod.fst ..) (cross P f) f (prod.fst ..) :=
  rect_factor (prod.isPullback ..) (prod.isPullback ..) rfl rfl

variable [ChartChow R.k] [Good (pt R.k)] [ChartDimAPI R.k]
variable {O : Layer S} {P : Payload R.k}

lemma quay_charted (ho : O.Valid) (hp : P.Valid) : Charted (Quay O P) :=
  load_charted hp (prod.isPullback ..) ho.charted

variable [Sound R] [NeZero O.level]

lemma quay_dim (ho : O.Valid) (hp : P.Valid) : DimLE (Quay O P) (D O P + 1) :=
  load_dim hp (prod.isPullback ..) ho.charted (space_dim ho) (add_dt ..)

end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
