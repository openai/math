module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run.PostClock
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pens

/-!
# Horizontal evaluation of stamps and paint

An `Ink` encompasses compatible stamp and paint evaluations in
one ring. Both allow arbitrary dependence on a parameter (`M`,
markers), but values on marker-independent paint or stamps are
`Plain`: fixed by a projection of the ring. Further the first-side
paint evaluation preserves the prefix subobject selected in the
challenge.

The truth conditions for paint are carried separately, used only
at the primary windows for the purposes of calibration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

namespace Run

variable (r : Run) (M : ℕ → Type) (b : Bool)

abbrev Wash := ∀ i, M i → Paint r.P.p (r.P.sheet b)

/-- Dye to Wash: ignore markers. -/
def tint : r.Dye b →+* r.Wash M b where
  toFun x i _ := x i
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem tint_apply (x : r.Dye b) (i a) : r.tint M b x i a = x i := rfl

def washOf : (∀ i, M i → (r.P.sheet b).O) →+* r.Wash M b where
  toFun x i a := Paint.ofO _ _ (x i a)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem washOf_apply (x) (i a) : r.washOf M b x i a = Paint.ofO _ _ (x i a) := rfl

def dyeNum (v : ℕ → ℕ) : r.Dye b := fun i => v i

end Run

structure Ink (r : Run) (M : ℕ → Type) (R : Type) [Ring R] where
  post : Postal r.kit M R
  wash (b) : r.Wash M b →+* R
  ofO (b x) : wash b (r.washOf M b x) = post.coeff b x
  plain (b x) : post.proj (wash b (r.tint M b x)) = wash b (r.tint M b x)
  prefix_first (x) :
    post.hi false r.b * wash false x * (1 - post.hi false r.b) = 0

namespace Ink

variable {r : Run} {M : ℕ → Type} {R : Type} [Ring R] (ink : Ink r M R)

/-- Evaluation on ordinary (unmarked) paint. -/
def dye (b : Bool) : r.Dye b →+* R := (ink.wash b).comp (r.tint M b)

theorem dye_apply (b x) : ink.dye b x = ink.wash b (r.tint M b x) := rfl

theorem proj_dye (b x) : ink.post.proj (ink.dye b x) = ink.dye b x := ink.plain b x

theorem dye_ofO (b) (x : ℕ → (r.P.sheet b).O) :
    ink.dye b (fun i => Paint.ofO _ _ (x i)) = ink.post.coeff b (fun i _ => x i) := ink.ofO ..

theorem dye_num (b v) :
    ink.dye b (r.dyeNum b v) = ink.post.coeff b (fun i _ => v i) := by
  unfold Run.dyeNum
  simpa only [map_natCast] using ink.dye_ofO b (fun i => v i)

end Ink

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
