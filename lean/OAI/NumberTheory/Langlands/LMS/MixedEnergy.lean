module

public import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Tactic.LinearCombination

/-!
# Mixed energy of two moves

For two moves x → x' and y → y', define mixQ to be the mixed term in the
squared length of their tensor. We show mixQ is antisymmetric separately,
tensor-additive, a cocycle in each argument, affine on segments and positive
semidefinite. Only needs CAT geometry (in particular not the
lattice apartment theorem).

This gives an alternative / shortcut for box calculus
(P1 realization Q; P7 wave-gaussian G1boxes).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open Langlands

variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A B E : Row C}

/-- Mixed energy: half the discrepancy from adding the two squared distances. -/
@[expose] public def mixQ (x x' : S A) (y y' : S B) : ℝ :=
  (dist (S.mul x y) (S.mul x' y') ^ 2 - dist x x' ^ 2 - dist y y' ^ 2) / 2

public theorem dist_mul_sq_mixQ (x x' : S A) (y y' : S B) :
    dist (S.mul x y) (S.mul x' y') ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 + 2 * S.mixQ x x' y y' := by
  unfold mixQ; ring

public theorem mixQ_comm (x x' : S A) (y y' : S B) :
    S.mixQ x x' y y' = S.mixQ y y' x x' := by
  unfold mixQ
  rw [← S.dist_act (.mulComm ..), S.act_mulComm, S.act_mulComm]
  ring

public theorem mixQ_swap_left (x x' : S A) (y y' : S B) :
    S.mixQ x' x y y' = -S.mixQ x x' y y' := by
  unfold mixQ
  rw [dist_comm x' x]
  apply le_antisymm
  · have h := CAT0.squared_diagonals (S.mul x y) (S.mul x' y) (S.mul x' y') (S.mul x y')
    simp only [S.dist_mul_left, S.dist_mul_right, dist_comm x' x, dist_comm y' y] at h
    linear_combination h / 2
  · -- Compare the two opposite side midpoints: distance is the full side length.
    have p : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have q : (1 / 2 : ℝ) ≤ 1 := by norm_num
    have h := dist_interp_interp_sq_le
      (S.mul x y) (S.mul x' y) (S.mul x y') (S.mul x' y') p q p q
    simp only [← (S.isometry_mul_left A y).interp x x',
      ← (S.isometry_mul_left A y').interp x x', S.dist_mul_left, S.dist_mul_right] at h
    linear_combination 2 * h

public theorem mixQ_swap_right (x x' : S A) (y y' : S B) :
    S.mixQ x x' y' y = -S.mixQ x x' y y' := by
  rw [S.mixQ_comm, S.mixQ_swap_left, S.mixQ_comm]

-- Obstruction to additivity; cyclically symmetric.
private def excess (x x' : S A) (y y' : S B) (z z' : S E) :=
  S.mixQ (S.mul x y) (S.mul x' y') z z' - (S.mixQ x x' z z' + S.mixQ y y' z z')

private theorem excess_rotate (x x' : S A) (y y' : S B) (z z' : S E) :
    S.excess x x' y y' z z' = S.excess y y' z z' x x' := by
  unfold excess
  rw [S.mixQ_comm (S.mul y z), S.mixQ_comm y y' x x', S.mixQ_comm z z' x x']
  have h := S.dist_act (.mulAssoc ..)
    (S.mul (S.mul x y) z) (S.mul (S.mul x' y') z')
  rw [S.act_mulAssoc, S.act_mulAssoc] at h
  unfold mixQ
  rw [h]
  ring

private theorem excess_swap (x x' : S A) (y y' : S B) (z z' : S E) :
    S.excess x x' y y' z' z = -S.excess x x' y y' z z' := by
  unfold excess
  rw [S.mixQ_swap_right, S.mixQ_swap_right x x', S.mixQ_swap_right y y']
  ring

public theorem mixQ_mul_left (x x' : S A) (y y' : S B) (z z' : S E) :
    S.mixQ (S.mul x y) (S.mul x' y') z z' = S.mixQ x x' z z' + S.mixQ y y' z z' := by
  -- Swapping x,x' and y,y' changes sign both twice and once.
  have h : S.excess x' x y' y z z' = S.excess x x' y y' z z' := by
    rw [S.excess_rotate, S.excess_swap, S.excess_rotate, S.excess_swap,
      S.excess_rotate, neg_neg]
  unfold excess at h
  rw [S.mixQ_swap_left, S.mixQ_swap_left x x', S.mixQ_swap_left y y'] at h
  linear_combination -h / 2

public theorem mixQ_mul_right (x x' : S A) (y y' : S B) (z z' : S E) :
    S.mixQ x x' (S.mul y z) (S.mul y' z') = S.mixQ x x' y y' + S.mixQ x x' z z' := by
  rw [S.mixQ_comm, S.mixQ_mul_left, S.mixQ_comm y, S.mixQ_comm z]

-- A positive defect which is bounded above and amplifies is impossible.
private theorem amplify (d : ∀ {B}, S B → S B → ℝ)
    (amp : ∀ {B} (y y' : S B), 0 < d y y' → 2 * d y y' ≤ d (S.mul y y) (S.mul y' y'))
    (c : ℝ) (bound : ∀ {B} (y y' : S B), d y y' ≤ c)
    (y y' : S B) : d y y' ≤ 0 := by
  by_contra! h
  let s := {r | ∃ B, ∃ z z' : S B, d z z' = r}
  have hs : d y y' ∈ s := ⟨_, y, y', rfl⟩
  have ht : BddAbove s := ⟨c, by rintro _ ⟨_, z, z', rfl⟩; exact bound z z'⟩
  have lub := isLUB_csSup ⟨_, hs⟩ ht
  have p := h.trans_le (lub.1 hs)
  obtain ⟨_, ⟨_, z, z', rfl⟩, hz, -⟩ := lub.exists_between (half_lt_self p)
  have h2 : 2 * d z z' ≤ sSup s :=
    (amp z z' ((half_pos p).trans hz)).trans (lub.1 ⟨_, _, _, rfl⟩)
  linarith only [h2, hz]

private theorem mixQ_cocycle_le (x v x' : S A) (y y' : S B) :
    S.mixQ x x' y y' ≤ S.mixQ x v y y' + S.mixQ v x' y y' := by
  rw [← sub_nonpos]
  refine S.amplify (fun z z' => S.mixQ x x' z z' - (S.mixQ x v z z' + S.mixQ v x' z z'))
    ?_ (((dist x v + dist v x') ^ 2 - dist x x' ^ 2) / 2) ?_ y y'
  · intro _ z z' _
    simp only [S.mixQ_mul_right]
    exact le_of_eq (by ring)
  · intro _ z z'
    have h := CAT0.quadrilateral (S.mul x z) (S.mul v z) (S.mul v z') (S.mul x' z')
    simp only [S.dist_mul_left, S.dist_mul_right] at h
    dsimp only [mixQ]
    linear_combination h / 2

public theorem mixQ_cocycle_left (x v x' : S A) (y y' : S B) :
    S.mixQ x x' y y' = S.mixQ x v y y' + S.mixQ v x' y y' := by
  refine le_antisymm (S.mixQ_cocycle_le ..) ?_
  linear_combination S.mixQ_cocycle_le x x' v y y' + S.mixQ_swap_left x' v y y'

public theorem mixQ_cocycle_right (x x' : S A) (y v y' : S B) :
    S.mixQ x x' y y' = S.mixQ x x' y v + S.mixQ x x' v y' := by
  rw [S.mixQ_comm, S.mixQ_cocycle_left _ v, S.mixQ_comm y, S.mixQ_comm v]

public theorem mixQ_le (x x' : S A) (y y' : S B) :
    S.mixQ x x' y y' ≤ dist x x' * dist y y' := by
  have h := pow_le_pow_left₀ dist_nonneg (S.dist_mul_le x x' y y') 2
  rw [S.dist_mul_sq_mixQ] at h
  linear_combination h / 2

public theorem abs_mixQ_le (x x' : S A) (y y' : S B) :
    |S.mixQ x x' y y'| ≤ dist x x' * dist y y' := by
  refine abs_le.mpr ⟨?_, S.mixQ_le ..⟩
  have h := S.mixQ_le x' x y y'
  rw [S.mixQ_swap_left, dist_comm] at h
  exact neg_le.mp h

public theorem mixQ_nonneg (x x' : S A) : 0 ≤ S.mixQ x x' x x' := by
  -- A negative diagonal would grow faster under doubling than the
  -- squared distance which bounds its magnitude.
  suffices h : -S.mixQ x x' x x' / (dist x x' ^ 2 + 1) ≤ 0 by
    simpa using (div_le_iff₀ (by positivity)).mp h
  refine S.amplify (fun y y' => -S.mixQ y y' y y' / (dist y y' ^ 2 + 1)) ?_ 1 ?_ x x'
  · intro B y y' p
    have neg : 0 < -S.mixQ y y' y y' := by simpa using (lt_div_iff₀ (by positivity)).mp p
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [S.mixQ_mul_right, S.mixQ_mul_left, S.dist_mul_sq_mixQ]
    linear_combination 2 * neg + 4 * sq_nonneg (S.mixQ y y' y y')
  · intro _ y y'
    rw [div_le_iff₀ (by positivity)]
    linarith only [(abs_le.mp (S.abs_mixQ_le y y' y y')).1]

variable {t : ℝ}

private theorem mixQ_interp_le (x x' : S A) (y y' : S B) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    S.mixQ x (interp x x' t) y y' ≤ t * S.mixQ x x' y y' := by
  have h := dist_interp_sq_le (S.mul x y') (S.mul x' y') (S.mul x y) ht ht'
  rw [dist_comm, S.dist_mul_right, dist_comm y' y, S.dist_mul_left,
    dist_comm (S.mul x' y'), ← (S.isometry_mul_left A y').interp] at h
  unfold mixQ
  rw [dist_comm x (interp ..), dist_interp_left x x' ht ht']
  linear_combination h / 2

public theorem mixQ_interp_left (x x' : S A) (y y' : S B) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    S.mixQ x (interp x x' t) y y' = t * S.mixQ x x' y y' := by
  refine le_antisymm (S.mixQ_interp_le x x' y y' ht ht') ?_
  have h := S.mixQ_interp_le x x' y' y ht ht'
  rwa [S.mixQ_swap_right, S.mixQ_swap_right x x', mul_neg, neg_le_neg_iff] at h

public theorem mixQ_interp_right (x x' : S A) (y y' : S B) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    S.mixQ x x' y (interp y y' t) = t * S.mixQ x x' y y' := by
  rw [S.mixQ_comm, S.mixQ_interp_left _ _ _ _ ht ht', S.mixQ_comm]

public theorem mixQ_swap (x x' : S A) (y y' : S B) : S.mixQ x' x y' y = S.mixQ x x' y y' := by
  unfold mixQ
  rw [dist_comm, dist_comm x' x, dist_comm y' y]

private theorem mixQ_cauchy_le (x x' : S A) (y y' : S B) :
    S.mixQ x x' y y' ≤ √(S.mixQ x x' x x') * √(S.mixQ y y' y y') := by
  rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num), ← mul_assoc]
  apply CAT0.quadratic_bound (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  intro t ht ht'
  have s := sub_nonneg.mpr ht'
  have s' : 1 - t ≤ 1 := sub_le_self _ ht
  have h := S.mixQ_nonneg (S.mul x y') (S.mul (interp x x' (1 - t)) (interp y' y t))
  simp only [S.mixQ_mul_left, S.mixQ_mul_right,
    S.mixQ_interp_left _ _ _ _ ht ht', S.mixQ_interp_right _ _ _ _ ht ht',
    S.mixQ_interp_left _ _ _ _ s s', S.mixQ_interp_right _ _ _ _ s s'] at h
  rw [S.mixQ_swap y y' y y', S.mixQ_comm y' y, S.mixQ_swap_right x x' y y'] at h
  rw [Real.sq_sqrt (S.mixQ_nonneg ..), Real.sq_sqrt (S.mixQ_nonneg ..)]
  linear_combination h

public theorem mixQ_cauchy (x x' : S A) (y y' : S B) :
    |S.mixQ x x' y y'| ≤ √(S.mixQ x x' x x') * √(S.mixQ y y' y y') := by
  refine abs_le.mpr ⟨?_, S.mixQ_cauchy_le ..⟩
  have h := S.mixQ_cauchy_le x' x y y'
  rw [S.mixQ_swap x x' x x', S.mixQ_swap_left] at h
  exact neg_le.mp h

end OAI.NumberTheory.Langlands.LMS
