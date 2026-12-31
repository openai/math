module

public import Mathlib.Algebra.Module.Prod
public import OAI.NumberTheory.Langlands.EN.Direction
public import OAI.NumberTheory.Langlands.HeatPlane
import OAI.NumberTheory.Langlands.CAT0Ray

/-!
# Successive temperature changes

Specializing the general flat-chart calculation (`heat:two`) to
temperature coordinates; in particular two readings with a joint piece.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open EN Lab

variable {K : LabelKit} {G : Geo K} {A B C : Lab K}

namespace HeatPlane

/-- The line of temperatures. -/
def temp (G : Geo K) (A : Lab K) : HeatPlane (State G A) ℝ where
  pt := anchor G A
  dot u v := u * v * rate G A
  pt_zero := anchor_zero ..
  dot_comm _ _ := by ring
  dot_add _ _ _ := by ring
  dot_smul _ _ _ := by rw [smul_eq_mul]; ring
  sq _ _ := by rw [dist_anchor, mul_pow, sq_abs, Real.sq_sqrt (rate_nonneg ..), pow_two]

lemma temp_pt (G : Geo K) (A : Lab K) (u : ℝ) : (temp G A).pt u = anchor G A u := rfl
lemma temp_dot (G : Geo K) (A : Lab K) (u v : ℝ) : (temp G A).dot u v = u * v * rate G A := rfl

lemma temp_dir (G : Geo K) (A : Lab K) (u : ℝ) : (temp G A).dir u = thermalDir G A u :=
  Tits.unique 0 fun _ ht => by rw [ray_zero _ _ ht, thermalDir_ray _ _ _ ht,
    temp_pt, smul_eq_mul, zero_warm]

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
variable (P : HeatPlane (State G A) U) (Q : HeatPlane (State G B) V)


/-- Tensor product of flat charts. -/
def tens : HeatPlane (State G (A.prod B)) (U × V) where
  pt u := P.pt u.1 ⊗ₑ Q.pt u.2
  dot u v := P.dot u.1 v.1 + Q.dot u.2 v.2
  pt_zero := by simp
  dot_comm _ _ := by rw [P.dot_comm, Q.dot_comm]
  dot_add _ _ _ := by simp; abel
  dot_smul _ _ _ := by simp [mul_add]
  sq _ _ := by rw [dist_tens_sq, P.sq, Q.sq]; rfl

lemma tens_pt (u : U × V) : (P.tens Q).pt u = P.pt u.1 ⊗ₑ Q.pt u.2 := rfl
lemma tens_dot (u v : U × V) :
    (P.tens Q).dot u v = P.dot u.1 v.1 + Q.dot u.2 v.2 := rfl

lemma tens_dir (u : U × V) : (P.tens Q).dir u = tensDir (P.dir u.1) (Q.dir u.2) :=
  Tits.unique 0 fun _ ht => by
    rw [ray_zero _ _ ht, tensDir_zero_ray _ _ ht, ray_zero _ _ ht, ray_zero _ _ ht]; rfl

/-- Transport by a change of coordinates. -/
def rename (e : Gate A B) : HeatPlane (State G B) U where
  pt u := push e (P.pt u)
  dot := P.dot
  pt_zero := by simp
  dot_comm := P.dot_comm
  dot_add := P.dot_add
  dot_smul := P.dot_smul
  sq _ _ := by rw [dist_push, P.sq]

lemma rename_pt (e : Gate A B) (u : U) : (P.rename e).pt u = push e (P.pt u) := rfl
lemma rename_dot (e : Gate A B) (u v : U) : (P.rename e).dot u v = P.dot u v := rfl


lemma sends_rename (e : Gate A B) (u : U) : SendsDir e (P.dir u) ((P.rename e).dir u) :=
  fun _ ht => by rw [ray_zero _ _ ht, ray_zero _ _ ht, rename_pt]

end HeatPlane

namespace EN

/-- Two-piece heat estimates. -/
structure HeatTwo (p : Piece A B) (q : Piece A C) (r : Piece A (B.prod C))
    (x : State G A) : Prop where
  subadd : entropy r x ≤ entropy p x + entropy q x
  decrease {t : ℝ} (ht : 0 ≤ t) : entropy q (heat p x t) ≤ entropy q x
  decrease_eq {t : ℝ} (ht : 0 ≤ t) (h : entropy r x = entropy p x + entropy q x) :
    entropy q (heat p x t) = entropy q x
  two {t : ℝ} (ht : 0 ≤ t) :
    dist (heat q (heat p x t) t) (heat r x t) ^ 2 ≤
      2 * t * (entropy q x - entropy q (heat p x t))
  two_eq {t : ℝ} (ht : 0 ≤ t) (h : entropy r x = entropy p x + entropy q x) :
    heat q (heat p x t) t = heat r x t
  bound {t J : ℝ} (ht : 0 ≤ t) (h : entropy p x + entropy q x - entropy r x ≤ J) :
    entropy q x - entropy q (heat p x t) ≤ 2 * (J + √(t * J * rate G C))

open HeatPlane


lemma heatTwo (p : Piece A B) (q : Piece A C) (r : Piece A (B.prod C))
    (h : ∀ a, r a = (p a, q a)) (x : State G A) : HeatTwo p q r x := by
  let P := (((temp G B).tens (temp G C)).tens (temp G r.rest)).rename r.coord.symm
  let u : (ℝ × ℝ) × ℝ := ((1, 0), 0)
  let v : (ℝ × ℝ) × ℝ := ((0, 1), 0)
  have huv : P.dot u v = 0 := by simp [P, u, v, rename_dot, tens_dot, temp_dot]
  have hv : P.dot v v = rate G C := by simp [P, v, rename_dot, tens_dot, temp_dot]
  have hp : readDir G p = P.dir u := by
    rw [readDir_eq G p ((Piece.fst ..).comp r) (by
      intro a b; change _ ↔ (r a).1 = (r b).1; rw [h, h])]
    refine Tits.unique 0 fun t ht => ?_
    rw [readDir_ray _ _ ht, readLine_comp, readLine_fst, P.ray_zero _ ht]
    simp [P, u, rename_pt, tens_pt, temp_pt]
  have hq : readDir G q = P.dir v := by
    rw [readDir_eq G q ((Piece.snd ..).comp r) (by
      intro a b; change _ ↔ (r a).2 = (r b).2; rw [h, h])]
    refine Tits.unique 0 fun t ht => ?_
    rw [readDir_ray _ _ ht, readLine_comp, readLine_snd, P.ray_zero _ ht]
    simp [P, v, rename_pt, tens_pt, temp_pt]
  have hr : readDir G r = P.dir (u + v) := by
    refine Tits.unique 0 fun t ht => ?_
    rw [readDir_ray _ _ ht, P.ray_zero _ ht]
    simp [P, u, v, rename_pt, tens_pt, temp_pt, readLine, anchor_prod]

  constructor <;> simp only [entropy, heat, hp, hq, hr]
  · exact P.subadd u v x
  · intro t ht
    simpa only [P.dot_comm v u, huv, mul_zero, sub_zero] using P.decrease v u x ht
  · intro t ht he
    simpa only [huv, mul_zero, sub_zero] using P.decrease_eq u v x ht he
  · intro t ht
    simpa only [huv, mul_zero, sub_zero] using P.two u v x ht
  · exact fun ht => P.two_eq u v x ht
  · intro t J ht he
    simpa only [huv, mul_zero, sub_zero] using
      P.decrease_bound u v x ht he ((min_le_right ..).trans hv.le)

end EN

end OAI.NumberTheory.Langlands
