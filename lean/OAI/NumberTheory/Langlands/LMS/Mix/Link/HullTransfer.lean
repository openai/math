module

public import OAI.NumberTheory.Langlands.LMS.Mix.Space.Compatible
public import OAI.NumberTheory.Langlands.LMS.Section

/-!
# Extending solar maps and sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Mix

open scoped Ac

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] [Rows.Mixable C]
  {X Y Z : C} {A B D : Row C} {g : Rows.Grade C}
  {S : LMS C}

structure Link (S T : LMS C) where
  f {A : Row C} : S A → T A
  map_act {A B : Row C} (e : A.Iso B) (x) : f (S.act e x) = T.act e (f x)
  map_sum {A B : Row C} (h : A.Same B) (x y) : f (S.sum h x y) = T.sum h (f x) (f y)
  map_mul {A B : Row C} (x : S A) (y : S B) : f (S.mul x y) = T.mul (f x) (f y)

namespace Link

open Space

variable {T : LMS C} (F : Link S T)

def ofSolar (R : S.Solar T) : Link S T := ⟨R.toFun, R.map_act, R.map_sum, R.map_mul⟩

def ofSection (p : S.Section) : Link S S where
  f _ := p _
  map_act e _ := (p.act e).symm
  map_sum h _ _ := p.sum h
  map_mul _ _ := p.mul _ _

def lift (x : Space S X) : Space T X :=
  fun g h => F.f (x g h)

theorem read_lift (p : Part g X A) (x : Space S X) :
    Fiber.read T p (F.lift x g) = F.f (Fiber.read S p (x g)) :=
  (F.map_act ((compPart p.mem).change p) _).symm

theorem arr_lift {x : Space S X} {y : Space S Y} {f} (h : Arr x f y) :
    Arr (F.lift x) f (F.lift y) := by
  constructor
  intro g _ _ p q
  have k := h.app g _ _ p q
  rw [Stable] at k
  rw [read_lift, read_lift, Stable, ← F.map_sum, ← F.map_act, k]

theorem lift_put (x : S A) : F.lift (put S A x) = put T A (F.f x) := by
  apply ext_row
  apply (Fiber.read T (Part.self A)).injective
  rw [read_lift, read_put, read_put]

theorem lift_tr (e : IsoA X Y) (x : Space S X) :
    F.lift (tr e x) = tr e (F.lift x) :=
  (tr_eq (F.arr_lift (tr_hom ..)) (F.arr_lift (tr_inv ..))).symm

theorem lift_pair (x : Space S X) (y : Space S Y) :
    F.lift (pair x y) = pair (F.lift x) (F.lift y) :=
  eq_pair (F.arr_lift (pair_fst ..)) (F.arr_lift (pair_snd ..))
    (F.arr_lift (pair_inl ..)) (F.arr_lift (pair_inr ..))

theorem lift_mul (x : Space S X) (y : Space S Y) :
    F.lift (Space.mul x y) = Space.mul (F.lift x) (F.lift y) := by
  refine binary (fun U V => ∀ (x : Space S U) (y : Space S V),
    F.lift (Space.mul x y) = Space.mul (F.lift x) (F.lift y)) ?_ ?_ ?_ ?_ ?_ X Y x y
  · intro A B x y
    obtain ⟨_, rfl⟩ := (put S A).surjective x
    obtain ⟨_, rfl⟩ := (put S B).surjective y
    rw [← put_mul, lift_put, lift_put, lift_put, F.map_mul, put_mul]
  · exact fun _ _ _ k _ _ => (Space.sub k).elim ..
  · intro _ _ _ k h i x y
    obtain ⟨_, _, rfl⟩ := pair_sep k x
    apply tr_injective (addMul ..)
    rw [← lift_tr, pair_mul, lift_pair, lift_pair, pair_mul, h, i]
  · intro _ _ _ k h i x y
    obtain ⟨_, _, rfl⟩ := pair_sep k y
    apply tr_injective (mulAdd ..)
    rw [← lift_tr, mul_pair, lift_pair, lift_pair, mul_pair, h, i]
  · intro _ _ _ _ e i h x y
    obtain ⟨_, rfl⟩ := tr_surjective e x
    obtain ⟨_, rfl⟩ := tr_surjective i y
    rw [← tr_mul, lift_tr, lift_tr, lift_tr, h, tr_mul]

variable (R : S.Solar T) (x y : Space S X)

theorem lift_shift (t) :
    (ofSolar R).lift (shift x t) = shift ((ofSolar R).lift x) t :=
  funext fun g => funext fun h => R.map_shift (x g h) t

theorem lift_dist_le :
    dist ((ofSolar R).lift x) ((ofSolar R).lift y) ≤ dist x y := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq, dist_sq]
  apply Finset.sum_le_sum
  intro g h
  rw [Fiber.dsq, Fiber.dsq, dite_eq_left h, dite_eq_left h]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg (R.dist_le (x g ⟨h⟩) (y g ⟨h⟩)) _)
    (compRow h).dim_pos.le

theorem lift_dist_zero : dist ((ofSolar R).lift x) 0 = dist x 0 := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq, dist_sq]
  apply Finset.sum_congr rfl
  intro g h
  simp only [Fiber.dsq, dite_eq_left h]
  change _ * dist (R (x g ⟨h⟩)) 0 ^ 2 = _
  rw [R.dist_zero]; rfl

end Link
end OAI.NumberTheory.Langlands.LMS.Mix
