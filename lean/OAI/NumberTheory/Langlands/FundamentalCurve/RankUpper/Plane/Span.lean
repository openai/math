module

public import OAI.NumberTheory.Langlands.ED.Division.UnaryPencil
import OAI.NumberTheory.Langlands.ED.RowLaws

/-!
# A two-variable telescope calculation

Use coordinates `x = u + v`, `y = u - v`. After pure pencil steps in `3u` and `3v`,
we're at split width 9 + 9. All sections are in the ideal of the x-pencil by unary
spanning and Künneth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.Plane

open ED ED.Division
open Matrix hiding row

abbrev Pair := Unit ⊕ Unit

def joint : Pair → GaussRat := Sum.elim 1 0
def left : Pair → GaussRat := Sum.elim (fun _ => 3/2) (fun _ => 3/2)
def right : Pair → GaussRat := Sum.elim (fun _ => 3/2) (fun _ => -(3/2))
def basis {d} (u v : d → GaussRat) : Matrix Pair d GaussRat :=
  .fromRows (row (u+v)) (row (u-v))

variable {d : Type} (u v : d → GaussRat)

theorem pull_joint : (twice joint).pull (basis u v) = twice (u+v) := by
  rw [twice_pull]
  congr 1
  funext i
  simp [joint, basis, row, vecMul, dotProduct, Fintype.sum_sum_type]

theorem pull_left : (twice left).pull (basis u v) = (9:ℕ) • twice u := by
  have e : left ᵥ* basis u v = (3:ℚ) • u := by
    funext i
    simp [left,basis,row,vecMul,dotProduct,Fintype.sum_sum_type,Rat.smul_def]
    ring
  rw [twice_pull,e,twice,Width.sq_smul, smul_comm]
  rw [show (3:ℚ)^2 = ((9:ℕ) : ℚ) by norm_num, Nat.cast_smul_eq_nsmul]
  rfl

theorem pull_right : (twice right).pull (basis u v) = (9:ℕ) • twice v := by
  have e : right ᵥ* basis u v = (3:ℚ) • v := by
    funext i
    simp [right,basis,row,vecMul,dotProduct,Fintype.sum_sum_type,Rat.smul_def]
    ring
  rw [twice_pull,e,twice,Width.sq_smul, smul_comm]
  rw [show (3:ℚ)^2 = ((9:ℕ) : ℚ) by norm_num, Nat.cast_smul_eq_nsmul]
  rfl

private abbrev nine : Width Unit := .diag (fun _ => 9)

private theorem split : twice left + twice right = nine.sum nine := by
  apply Width.ext
  rintro (_|_) (_|_) <;>
    norm_num [left,right,twice,nine,Width.diag,Rat.smul_def]

variable [Division] [Laws]

private theorem divide [UnaryPencil]
    (f : Arrow (Width.sum 0 0) (nine.sum nine)) :
    ∃ g h, f = comp (box (sqS 0 1) (Division.id 0)) g +
      comp (box (sqT 0 1) (Division.id 0)) h := by
  induction f using box_induction with
  | box a b =>
    obtain ⟨g,h,rfl⟩ := UnaryPencil.span a
    exact ⟨box g b, box h b, by rw [← box_comp, ← box_comp, id_comp, add_box]⟩
  | add _ _ f g =>
    obtain ⟨a,b,rfl⟩ := f
    obtain ⟨c,d,rfl⟩ := g
    exact ⟨a+c, b+d, by rw [Laws.comp_add,Laws.comp_add,add_add_add_comm]⟩

private theorem transfer {W V U W' V' U' : Width Pair}
    {a b : Arrow W V} {a' b' : Arrow W' V'}
    (h : ∀ f : Arrow W U, ∃ g k, f = comp a g + comp b k)
    (hw : W = W') (hv : V = V') (hu : U = U')
    (ha : symbol a = symbol a') (hb : symbol b = symbol b')
    (f : Arrow W' U') : ∃ g k, f = comp a' g + comp b' k := by
  subst W V U
  rw [← Laws.symbol_injective ha, ← Laws.symbol_injective hb]
  exact h f

theorem span [UnaryPencil] (f : Arrow 0 (0 + twice left + twice right)) :
    ∃ g h, f = comp (sqS 0 joint) g + comp (sqT 0 joint) h := by
  have e : row (1 : Unit → GaussRat) *
      Matrix.fromCols 1 (0 : Matrix Unit Unit GaussRat) = row joint := by
    apply Matrix.ext; intro i j
    cases j <;> simp [Matrix.mul_apply,row,joint]
  apply transfer divide _ _ _ _ _ f
  · exact Width.sum_zero_zero
  · apply Width.ext
    rintro (_|_) (_|_) <;> simp [twice,joint]
  · rw [zero_add, split]
  · rw [Laws.symbol_box, Laws.symbol_id, Laws.changeVars_one, mul_one,
      symbol_sqS, symbol_sqS, Laws.changeVars_changeVars, e]
  · rw [Laws.symbol_box, Laws.symbol_id, Laws.changeVars_one, mul_one,
      symbol_sqT, symbol_sqT, Laws.changeVars_changeVars, e]

end OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.Plane
