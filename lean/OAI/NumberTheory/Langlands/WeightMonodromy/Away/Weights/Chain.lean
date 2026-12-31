module

public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.RankHomGrid
public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.RelA.Conveys
import OAI.NumberTheory.Langlands.RelA.Distance
import OAI.NumberTheory.Langlands.Score.Crossing

/-!
# Word action on scores and low-rank comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

variable {D : Ac} [Abel D] [Measured D] [LengthComplete D] {X : D}

section

variable (e : IsoA X X) (x y : Score2 (Sb X))

def turn : Score2 (Sb X) := e.rankHom.mapScore2 x

lemma turn_ge (t) : (turn e x).ge t = e.hom.push (x.ge t) :=
  e.ge_score ..

lemma turn_dist : dist (turn e x) (turn e y) = dist x y := by
  have h := e.rankHom.d2_mapScore x y
  rw [IsoA.scale_rankHom, Real.sqrt_one, one_mul] at h
  exact h

lemma turn_range {a b : ℝ} (h : x.InRange a b) : (turn e x).InRange a b :=
  h.mapScore _

lemma turn_zero : turn e 0 = 0 := by
  ext t : 2
  exact congrArg (fun z => z.ge t) e.rankHom.mapScore_zero

end

variable {I : Type*} (e f : I → IsoA X X)

def route (x : Score2 (Sb X)) : List I → Score2 (Sb X)
  | [] => x
  | i :: l => turn (e i) (route x l)

variable (x y : Score2 (Sb X)) (l : List I)

lemma route_dist : dist (route e x l) (route e y l) = dist x y := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (turn_dist ..).trans ih

lemma route_zero : route e 0 l = 0 := by
  induction l <;> simp_all [route, turn_zero]

lemma route_size : dist (route e x l) 0 = dist x 0 := by
  rw [← route_dist e x 0 l, route_zero]

lemma route_pair : pairing (route e x l) (route e y l) = pairing x y := by
  rw [pairing, pairing, route_size, route_size, route_dist]

lemma route_fix (h : ∀ i, turn (e i) x = x) : route e x l = x := by
  induction l <;> simp_all [route]

lemma route_near {a : ℝ} (h : ∀ i, dist x (turn (e i) x) ≤ a) :
    dist x (route e x l) ≤ l.length * a := by
  induction l with
  | nil => simp [route]
  | cons i l ih =>
    rw [route, List.length_cons, Nat.cast_add, add_mul, Nat.cast_one, one_mul, add_comm]
    apply (dist_triangle ..).trans
    exact add_le_add (h i) ((turn_dist ..).le.trans ih)

lemma route_range {a b : ℝ} (h : x.InRange a b) : (route e x l).InRange a b := by
  induction l with
  | nil => exact h
  | cons i l ih => exact turn_range _ _ ih

variable {ε : ℝ} (h : ∀ i, (len D).rk ((e i).hom - (f i).hom) ≤ ε)
include h

lemma route_cuts (t) :
    dist ((route e x l).ge t) ((route f x l).ge t) ≤ l.length * (2 * ε) := by
  induction l with
  | nil => simp [route]
  | cons i l ih =>
    rw [route, route, turn_ge, turn_ge, List.length_cons, Nat.cast_add, add_mul, Nat.cast_one,
      one_mul]
    apply (dist_triangle ..).trans
    refine add_le_add (((e i).hom.dist_push_le _ _).trans ih) ?_
    rw [← RelA.asRel_push, ← RelA.asRel_push]
    apply (RelA.dist_push_left ..).trans
    rw [RelA.dist₁_asRel_asRel]
    exact mul_le_mul_of_nonneg_left (h i) (by norm_num)

lemma route_close {B ρ : ℝ} (he : 0 ≤ ε) (hB : 0 ≤ B)
    (hy : y.InRange (-B) B) (dy : dist x y ≤ ρ)
    (small : 8 * B ^ 2 * (l.length * (2 * ε)) ≤ ρ ^ 2) :
    dist (route e x l) (route f x l) ≤ 3 * ρ := by
  have d : dist (route e y l) (route f y l) ≤ ρ := by
    apply le_of_sq_le_sq _ (dist_nonneg.trans dy)
    refine le_trans ?_ small
    exact Score.d2_sq_le_of_ge_rdist hB (by positivity) (route_range _ _ _ hy)
      (route_range _ _ _ hy) (fun t _ _ => route_cuts e f y l h t)
  apply (dist_triangle4 _ (route e y l) (route f y l) _).trans
  rw [route_dist, route_dist, dist_comm y]
  linarith

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
