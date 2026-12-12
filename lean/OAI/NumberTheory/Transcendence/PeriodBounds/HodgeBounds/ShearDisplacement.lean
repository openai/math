module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HodgeCoefficients
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCoefficient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Complex
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Coordinates

/-!
# Shear displacement via Hodge pitches

*Arithmetic estimates* §H. We only need between equal letters. No need to assume
a uniform frame bound here.

For related shear algebra compare `IteratedPeriods.IntegralTransport`,
`Schanuel.Microstates.LinearAction`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "Op" => Matrix I I
local notation "Both" => Matrix (I ⊕ I) (I ⊕ I)

section
variable {R : Type} [CommRing R]

def shearBlock (hot : Bool) (M : Op R) : Both R :=
  if hot then fromBlocks 1 0 Mᵀ 1 else fromBlocks 1 M 0 1

lemma det_shearBlock (hot : Bool) (M : Op R) : (shearBlock hot M).det = 1 := by
  cases hot
  · rw [shearBlock, ite_eq_right (by decide), det_fromBlocks_zero₂₁, det_one, mul_one]
  · rw [shearBlock, ite_eq_left rfl, det_fromBlocks_zero₁₂, det_one, mul_one]

lemma shearBlock_add (hot : Bool) (M N : Op R) :
    shearBlock hot (M + N) = shearBlock hot M * shearBlock hot N := by
  unfold shearBlock
  split <;> simp [fromBlocks_multiply, add_comm]

omit [Fintype I] in
lemma shearBlock_zero (hot : Bool) : shearBlock hot (0 : Op R) = 1 := by simp [shearBlock]

omit [Fintype I] in
lemma shearBlock_single (hot : Bool) (i j : I) (z : R) :
    shearBlock hot (single i j z) =
      if hot then 1 + single (.inr j) (.inl i) z else 1 + single (.inl i) (.inr j) z := by
  unfold shearBlock
  split <;> ext (_|_) (_|_) <;> simp [single, one_apply, and_comm]

lemma pluck_single (rev : Bool) (j : I) (v : I → R) :
    pluck rev j v = ∑ i, single i j (if rev then -v i else v i) := by
  ext
  simp [Matrix.sum_apply, single, ite_and, eq_comm]

omit [Fintype I] in
lemma shearBlock_map {S : Type} [CommRing S] (f : R →+* S)
    (hot : Bool) (M : Op R) : (shearBlock hot M).map f = shearBlock hot (M.map f) := by
  ext (_|_) (_|_) <;> cases hot <;> simp [shearBlock, one_apply]

end

lemma shearBlock_frame (hot rev : Bool) (j : I) (v : I → ℂ) (S : Op ℂ)
    (h : IsUnit S) :
    shearBlock hot (pluck rev j v) * fromBlocks S 0 0 1 =
      fromBlocks S 0 0 1 * shearBlock hot (pluck rev j (frameCoords hot S v)) := by
  cases hot <;> simp [shearBlock, frameCoords, fromBlocks_multiply,
    mul_pluck, mulVec_mulVec, OAI.NumberTheory.Transcendence.MumfordTate.Spec.mat_mul_inv h]
  rw [← mulVec_transpose, ← mul_pluck, transpose_mul, transpose_transpose]

section

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} [StateSpace.ComplexFacts]

def impact (hot : Bool) (x : ComplexState A t (I ⊕ I)) (M : Op ℂ) : ℝ :=
  dist (x.wire (shearBlock hot M)) x

lemma impact_zero (hot : Bool) (x : ComplexState A t (I ⊕ I)) :
    impact hot x 0 = 0 := by rw [impact, shearBlock_zero, StateSpace.wire_one, dist_self]

lemma impact_add (hot : Bool) (x : ComplexState A t (I ⊕ I)) (M N : Op ℂ) :
    impact hot x (M + N) ≤ impact hot x M + impact hot x N := by
  have hM : (shearBlock hot M).det ≠ 0 := by simp [det_shearBlock]
  have hN : (shearBlock hot N).det ≠ 0 := by simp [det_shearBlock]
  rw [impact, shearBlock_add, StateSpace.wire_mul hM hN, add_comm]
  exact (dist_triangle _ (x.wire (shearBlock hot M)) _).trans_eq (by
    rw [(StateSpace.isometry_wire hM).dist_eq]; rfl)

lemma impact_sum {ι : Type} (hot : Bool) (x : ComplexState A t (I ⊕ I))
    (s : Finset ι) (M : ι → Op ℂ) :
    impact hot x (∑ i ∈ s, M i) ≤ ∑ i ∈ s, impact hot x (M i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [impact_zero]
  | insert _ _ h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (impact_add ..).trans (add_le_add le_rfl ih)

lemma impact_frame (hot rev : Bool) (j : I) (v : I → ℂ)
    (S : Op ℂ) (h : IsUnit S) (x y : ComplexState A t I) :
    impact hot ((x.wire S).ctensor y) (pluck rev j v) =
      impact hot (x.ctensor y) (pluck rev j (frameCoords hot S v)) := by
  have hd := ((isUnit_iff_isUnit_det _).mp h).ne_zero
  have ho : (1 : Op ℂ).det ≠ 0 := by simp
  have hx : (fromBlocks S 0 0 (1 : Op ℂ)).det ≠ 0 := by
    rw [det_fromBlocks_zero₂₁, det_one, mul_one]
    exact hd
  have he := StateSpace.wire_ctensor hd ho x y
  rw [StateSpace.wire_one] at he
  rw [impact, ← he, ← StateSpace.wire_mul _ hx, shearBlock_frame hot rev j v S h,
    StateSpace.wire_mul hx, (StateSpace.isometry_wire hx).dist_eq]
  · rfl
  · simp [det_shearBlock]
  · simp [det_shearBlock]

variable
    (glue : ∀ x y : I → ComplexState A t Unit, (StateSpace.cfamily x).ctensor (StateSpace.cfamily y) =
      StateSpace.cfamily (Sum.elim x y))
    (pairing : ∀ (w : I ⊕ I → ComplexState A t Unit) (i j : I ⊕ I), i ≠ j → ∀ z,
      dist ((StateSpace.cfamily w).wire (1 + single i j z)) (StateSpace.cfamily w) =
        dist ((pair (w i) (w j)).wire (upper z)) (pair (w i) (w j)))

include glue pairing

local notation "P" => ComplexState A t Unit

omit [A.FlagInterpolation] [A.Fold] [StateSpace.ComplexFacts] in
lemma impact_letter
    {a : P} {C : ℝ} (ha : ShearBound a a C)
    (x : I → P) (i j : I) (hi : x i = a)
    (z : ℂ) (hot : Bool) :
    impact hot ((StateSpace.cfamily x).ctensor (StateSpace.cfamily fun _ => a)) (single i j z) ≤
      C * ‖z‖ := by
  rw [glue, impact, shearBlock_single]
  split
  · rw [pairing _ (.inr _) (.inl _) (by simp), Sum.elim_inl, Sum.elim_inr, hi]
    exact ha.2 z
  rw [pairing _ (.inl _) (.inr _) (by simp), Sum.elim_inl, Sum.elim_inr, hi]
  exact ha.2 z

open OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.IteratedPeriods

theorem impact_bound
    {a : P} {C : ℝ} (ha : ShearBound a a C)
    {hot : Bool} {v : I → ℂ}
    {B : Pairing I} {p : I → ℤ} {F : Filtration I} {S : Op ℂ}
    (hv : Tone hot F v) (real : star v = v)
    (s : PolarizedFlagFrame B F p S) (anti : Antipodal B 0 F)
    (x : I → P) (hx : ∀ i, p i = 0 → x i = a)
    (rev : Bool) (j : I) :
    impact hot (((StateSpace.cfamily x).wire S).ctensor (StateSpace.cfamily fun _ => a))
      (pluck rev j v) ≤ Fintype.card I * (C * pitch hot B v) := by
  rw [impact_frame hot rev j v S s.isUnit, pluck_single,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (impact_sum ..).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases h : p i = 0
  · refine (impact_letter glue pairing ha x i j (hx i h) _ _).trans
      (mul_le_mul_of_nonneg_left ?_ ha.1)
    cases rev <;> simpa using hv.frameCoords_bound real s anti i
  rw [hv.frameCoords_zero real s anti i h, neg_zero, ite_self, single_zero, impact_zero]
  exact mul_nonneg ha.1 (Real.sqrt_nonneg _)

end
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
