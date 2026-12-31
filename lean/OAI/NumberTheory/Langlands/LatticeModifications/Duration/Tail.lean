module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Studio

/-!
# Tail rectangle really is under the origin

As in MS `force:env`. For checking the definition/convention.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open ArithmeticIntersections Arith EN

section
variable {ι : Type} [DecidableEq ι] {K : LabelKit} {C : Ac.{0}} [Tensor C] [Rows C]
  (J : SGFun K.groupoid (Row.core C))
  {S : LMS C} {κ : ι → Lab K}

private lemma act_small {A B : Row C} {x : S A} (e : A.Iso B) (hx : x ≤ 0) :
    S.act e x ≤ 0 := by simpa using S.act_mono e hx

lemma fold_small (x : ∀ i, S (J.row (κ i))) (h : ∀ i, x i ≤ 0) {a} (t : Tree a) :
    fold J x t ≤ 0 := by
  induction t with
  | nil => rw [fold]
  | single i => rw [fold]; exact act_small _ (h i)
  | cat _ _ _ ih jh =>
    rw [fold]
    apply act_small
    apply act_small
    simpa only [S.mul_zero_zero] using S.mul_mono ih jh

lemma batch_small (x : ∀ i, S (J.row (κ i))) (a) (h : ∀ i, x i ≤ 0) :
    batch J x a ≤ 0 :=
  fold_small _ _ h _

end

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] (f : Festival B T R)
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
  (r : Station I l y) (A : Badges)

lemma rectangle_small (d : I → Badge → ℝ) (i : I) (h : ∀ b, 0 ≤ d i b) (X : r.poses A i) :
    rectangle f r A d i X ≤ 0 := by
  apply batch_small
  intro j
  unfold signal
  split
  · apply batch_small
    intro k
    exact clip_le _ _ (mul_nonneg (Micro.M_pos _).le (h _))
  · exact le_rfl

open PressureRoots

lemma rectangle_small_time (s : Span I) (i : I)
    (h : minDuration r A i (s.W i) ≤ s.T i) (X : r.poses A i) :
    rectangle f r A (time r s.T) i X ≤ 0 :=
  rectangle_small f r A _ i
    (fun _ => div_nonneg ((Finset.sum_nonneg fun _ _ => le_max_left ..).trans h) (sq_nonneg _)) X

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
