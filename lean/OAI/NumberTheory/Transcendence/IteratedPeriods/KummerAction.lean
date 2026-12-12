module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeSplitting
public import OAI.NumberTheory.Transcendence.IteratedPeriods.KummerFrames
public import OAI.NumberTheory.Transcendence.IteratedPeriods.KummerPaths
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

import OAI.NumberTheory.Transcendence.IteratedPeriods.PuncturedLinePaths

/-!
# The rank-two Kummer action

Conjugation of the unit and Tate characters by a lower unipotent matrix
splits the moving Hodge action. The unipotent coordinate of the variation
is minus the logarithmic displacement divided by the Tate period, with
integer multiplicity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.KummerVariation

open Matrix Groups Filter Topology KummerPath
open scoped unitInterval

local notation "ι₂" => Fin 2

section

variable {R S : Type} [CommRing R] [CommRing S]

lemma kummerShear_val (a : R) : (kummerShear a).val = !![1,0; a,1] := rfl

lemma kummerShear_zero : kummerShear (0 : R) = 1 := Units.ext (one_fin_two (α := R)).symm

lemma kummerShear_mul (a b : R) : kummerShear a * kummerShear b = kummerShear (a+b) :=
  Units.ext (by rw [Units.val_mul, kummerShear_val, kummerShear_val, kummerShear_val]; simp)

lemma map_kummerShear (f : R →+* S) (a : R) :
    GeneralLinearGroup.map f (kummerShear a) = kummerShear (f a) := by
  apply Units.ext
  change (kummerShear a).val.map f = _
  ext i j; fin_cases i <;> fin_cases j <;> simp [kummerShear_val]

def tateScaling (u : Rˣ) : GL ι₂ R where
  val := !![1,0; 0,u.val]
  inv := !![1,0; 0,(u⁻¹).val]
  val_inv := by simp [one_fin_two]
  inv_val := by simp [one_fin_two]

lemma tateScaling_val (u : Rˣ) : (tateScaling u).val = !![1,0; 0,u.val] := rfl

lemma tateScaling_eq_diagonal (u : Rˣ) :
    (tateScaling u).val = diagonal ![1,u.val] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tateScaling_val]

lemma tateScaling_mul_kummerShear (u : Rˣ) (a : R) :
    tateScaling u * kummerShear a = kummerShear (u.val * a) * tateScaling u := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, kummerShear_val, tateScaling_val, kummerShear_val]
  simp

@[fun_prop] lemma continuous_kummerShear [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (kummerShear (R := R)) := by
  apply Units.continuous_iff.mpr
  constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [kummerShear] <;> fun_prop

end

/-! ## Hodge -/

def tateCharacter (t : HT) : ℂˣ := (t.1 * t.2)⁻¹

lemma tateCharacter_val (t : HT) : (tateCharacter t).val = hodgeChar (-1,-1) t := by
  simp [tateCharacter, hodgeChar_apply, mul_comm]

def hodgeAction (z : ℂ) (t : HT) := kummerShear z * tateScaling (tateCharacter t) * (kummerShear z)⁻¹

lemma hodgeAction_zero (t : HT) : hodgeAction 0 t = tateScaling (tateCharacter t) := by
  simp [hodgeAction, kummerShear_zero]

lemma hodgeAction_val (z : ℂ) (t : HT) :
    (hodgeAction z t).val = !![1,0; z - (tateCharacter t).val * z, (tateCharacter t).val] := by
  rw [hodgeAction, Units.val_mul, Units.val_mul, tateScaling_val]
  simp [kummerShear, sub_eq_add_neg]

/-- The nonnegative labels of the weights, with Hodge weights `-weight i`. -/
def weight (i : ι₂) : ℕ := 2 * i.val

theorem isHodgeSplitting_hodgeAction (z : ℂ) :
    IsHodgeSplitting (hodgeAction z) weight Fin.val (kummerShear z) := by
  refine IsHodgeSplitting.iff_action.mpr fun t => ?_
  rw [← Units.val_mul, hodgeAction, inv_mul_cancel_right, Units.val_mul, tateScaling_eq_diagonal]
  congr 2
  funext i
  fin_cases i <;> norm_num [hodgeBidegree, weight, tateCharacter_val, hodgeChar_apply]

theorem isWeightAdapted_hodgeAction (z : ℂ) : IsWeightAdapted (hodgeAction z) weight := by
  apply (isHodgeSplitting_hodgeAction z).adapted
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [weight, kummerShear_val]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [hodgeBidegree, weight, IsConjugateBidegree]
    simp [IsHodgeSplitting.conjMat, kummerShear, Matrix.mul_apply, Fin.sum_univ_two]

@[fun_prop] lemma continuous_hodgeAction : Continuous hodgeAction := continuous_pi fun _ => by
  unfold hodgeAction; fun_prop

lemma kummerShear_mul_hodgeAction (z w : ℂ) (t : HT) :
    kummerShear w * hodgeAction z t = hodgeAction (w + z) t * kummerShear w := by
  rw [hodgeAction, hodgeAction, ← kummerShear_mul, _root_.mul_inv_rev]
  group

/-! ## Level -/

def logarithmicShift (k : ℤ) (p : C(I,ℂ)) : ℂ := -k * (logDisplacement p / tatePeriod)

lemma logarithmicShift_zero (k : ℤ) : logarithmicShift k 0 = 0 := by
  simp [logarithmicShift, logDisplacement_zero]

lemma eventually_logarithmicShift_segment :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      logarithmicShift 1 (Path.segment 0 z).toContinuousMap = -tatePeriod⁻¹ * Complex.log (1+z) := by
  have h := (PathLimit.segment (tendsto_const_nhds (x := (0:ℂ))) (tendsto_id (x := 𝓝 (0:ℂ)))).mapLimit
  rw [Path.segment_same] at h
  have av : AvoidsPole 0 := fun _ => by simp
  filter_upwards [h.eventually av.eventually_logDisplacement] with z hz
  simp only [id_eq] at hz
  rw [logarithmicShift, hz.2, logDisplacement_zero]
  simp [mul_comm, div_eq_mul_inv]

end OAI.NumberTheory.Transcendence.IteratedPeriods.KummerVariation
