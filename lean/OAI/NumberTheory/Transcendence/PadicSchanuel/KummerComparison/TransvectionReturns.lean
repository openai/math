module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.RaisingOperators
public import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.ReturnTests
import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MeasurementScales
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Transvection return tests

The elementary transvection on adjacent coordinates produces a horizontal disc
of split Tate profiles. We verify the interpolation criterion and use the disc
to construct a return test with a prescribed arithmetic marking.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Transvection
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter
open Matrix
open scoped Topology

variable {d : ℕ} (j : Fin d)

local notation "ι" => Fin (d+1)

section
variable {R S : Type} [CommRing R] [CommRing S]

lemma ne : j.succ ≠ j.castSucc := j.castSucc_lt_succ.ne'

/-- The transvection with its off-diagonal entry in row `j.succ` and column `j.castSucc`. -/
def adjacentTransvection (x : R) : GL ι R where
  val := transvection j.succ j.castSucc x
  inv := transvection j.succ j.castSucc (-x)
  val_inv := by simp [transvection_mul_transvection_same _ _ (ne j)]
  inv_val := by simp [transvection_mul_transvection_same _ _ (ne j)]

lemma adjacentTransvection_val (x : R) : (adjacentTransvection j x).val = 1 + single j.succ j.castSucc x := rfl

@[simp] lemma adjacentTransvection_zero : adjacentTransvection j (0 : R) = 1 := Units.ext (transvection_zero ..)

lemma adjacentTransvection_add (x y : R) : adjacentTransvection j (x+y) = adjacentTransvection j x * adjacentTransvection j y :=
  Units.ext (transvection_mul_transvection_same _ _ (ne j) x y).symm

lemma adjacentTransvection_inv (x : R) : (adjacentTransvection j x)⁻¹ = adjacentTransvection j (-x) := Units.ext rfl

lemma map_adjacentTransvection (f : R →+* S) (x : R) :
    GeneralLinearGroup.map f (adjacentTransvection j x) = adjacentTransvection j (f x) := by
  apply Units.ext
  change (adjacentTransvection j x).val.map f = _
  rw [adjacentTransvection_val, adjacentTransvection_val, Matrix.map_add, Matrix.map_one, Matrix.map_single] <;> simp

lemma beam_mul_adjacentTransvection (w : ι → ℕ) (h : w j.succ = w j.castSucc + 1) (c : Rˣ) (x : R) :
    beam w c * adjacentTransvection j x = adjacentTransvection j (c.val*x) * beam w c := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, beam_val, adjacentTransvection_val, adjacentTransvection_val, mul_add, add_mul,
    mul_one, one_mul, add_right_inj]
  ext i k
  rw [diagonal_mul, mul_diagonal, single, single]
  dsimp
  split
  next e =>
    rcases e with ⟨rfl,rfl⟩
    rw [h, pow_succ, mul_assoc, mul_comm]
  next => rw [mul_zero, zero_mul]

variable (d R) in
def signs (a : ℕ) : GL ι R := beam Fin.val ((-1)^a)

/-- The adjacent transvection multiplied on the left by the `a`th power of the
alternating diagonal sign matrix. -/
def signedTransvection (a : ℕ) (x : R) : GL ι R :=
  signs d R a * adjacentTransvection j x

@[simp] lemma signedTransvection_zero (x : R) : signedTransvection j 0 x = adjacentTransvection j x := by simp [signedTransvection, signs]

lemma signed (a : ℕ) (x : R) :
    signedTransvection j a x = adjacentTransvection j ((-1)^a * x) * signs d R a := by
  rw [signedTransvection, signs, beam_mul_adjacentTransvection j Fin.val rfl]; simp

lemma map_signedTransvection (f : R →+* S) (a : ℕ) (x : R) :
    GeneralLinearGroup.map f (signedTransvection j a x) = signedTransvection j a (f x) := by
  simp only [signedTransvection, signs, map_mul, map_adjacentTransvection, map_beam, map_pow]
  rw [show Units.map f.toMonoidHom (-1) = -1 from Units.ext (show f (-1) = -1 by simp)]

lemma signedTransvection_add (a : ℕ) (x y : R) : signedTransvection j a (x+y) = signedTransvection j a x * signedTransvection j 0 y := by
  rw [signedTransvection_zero, signedTransvection, signedTransvection, adjacentTransvection_add, mul_assoc]

lemma beam_mul_signedTransvection (c : Rˣ) (a : ℕ) (x : R) :
    beam Fin.val c * signedTransvection j a x = signedTransvection j a (c.val*x) * beam Fin.val c := by
  rw [signedTransvection, signedTransvection, signs, ← mul_assoc, ← map_mul, mul_comm c, map_mul, mul_assoc,
    beam_mul_adjacentTransvection j Fin.val rfl, mul_assoc]

lemma signedTransvection_one_mul_self (x : R) : signedTransvection j 1 x * signedTransvection j 1 x = 1 := by
  nth_rw 1 [signed]
  rw [signedTransvection, mul_assoc, ← mul_assoc (signs ..), signs, ← map_mul]
  simp [← adjacentTransvection_add]

lemma hasLeadingUnitAt_signedTransvection {v : ι → R} (hv : HasLeadingUnitAt j.castSucc v) (x : R) (hx : IsUnit x) :
    HasLeadingUnitAt j.succ ((signedTransvection j 1 x).val *ᵥ v) := by
  rw [signedTransvection, Units.val_mul, signs, adjacentTransvection_val, ← mulVec_mulVec, add_mulVec, one_mulVec,
    single_mulVec_eq, beam_val]
  refine ⟨?_,fun k hk => ?_⟩
  · rw [mulVec_diagonal, Pi.add_apply, hv.2 _ j.castSucc_lt_succ, zero_add,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    exact ((Units.isUnit _).pow _).mul (hx.mul hv.1)
  · rw [mulVec_diagonal, Pi.add_apply, hv.2 _ (j.castSucc_lt_succ.trans hk),
      Pi.smul_apply, Pi.single_eq_of_ne hk.ne', smul_zero, add_zero, mul_zero]

end

/-! ## Germ calculations -/

open Specialization
open scoped Matrix.Norms.Operator

variable {I : Type} {u : Ultrafilter I}

lemma linearGerm_adjacentTransvection (u : Ultrafilter I) {R : Type} [CommRing R] (x : I → R) :
    linearGerm u (fun i => adjacentTransvection j (x i)) = adjacentTransvection j (seqGerm u x) := by
  ext k l
  simp only [linearGerm_val, matrixGerm_apply, adjacentTransvection_val, Matrix.add_apply, one_apply,
    single, of_apply]
  split_ifs <;> rfl

lemma matrixGerm_signedTransvection (u : Ultrafilter I) {R : Type} [CommRing R] (a : ℕ) (x : I → R) :
    matrixGerm u (fun i => (signedTransvection j a (x i)).val) = (signedTransvection j a (seqGerm u x)).val := by
  rw [← linearGerm_val]
  simp only [signedTransvection, signs, linearGerm_mul, linearGerm_adjacentTransvection, linearGerm_beam]
  rw [show unitGerm u (fun _ => (-1 : Rˣ)^a) = (-1)^a from Units.ext (by simp; rfl)]

def weights (d m : ℕ) (i : Fin (d+1)) : ℕ := m + i.val

lemma weights_succ (m) : weights d m j.succ = weights d m j.castSucc + 1 := rfl

def transvectionProfile (m : ℕ) (x : UltraGerm u ℂ) : Profile u ι :=
  coincidentProfile (weights d m) Fin.val (adjacentTransvection j x)

lemma signs_sub (K : LogScale u) (a : ℕ) : K.All .sub (signs d (UltraGerm u ℂ) a).val := by
  refine LogScale.All.beam _ K.sub_one ?_
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  induction a with
  | zero => simpa using (K.sub_one (A := ℂ))
  | succ a ih => rw [pow_succ, mul_neg, mul_one]; exact ih.neg

variable {K S : LogScale u} {D : WeightScale K} {N : ℕ}

lemma arrow {m a : ℕ} (hs : IntermediateScale K S) (x : UltraGerm u ℂ)
    (tame : (transvectionProfile j m x).ScaledTame D S N)
    (y : I → ℤ)
    (err : K.Tiny ((-1)^a * seqGerm u (fun i => (y i : ℂ)) - x)) :
    (coincidentProfile (weights d m) Fin.val 1).ScaledArrow D S (transvectionProfile j m x)
      (matrixGerm u (fun i => (signedTransvection j a (y i)).val)) := by
  refine coincidentProfile_arrow_of_model hs ?_ tame.dorm (signs d _ a).val ?_ ?_ ?_
  · rw [WeightScale.dress, mul_one, inv_mul_cancel]
    exact LogScale.Guard.one
  · refine D.turn_sub _ _ (signs_sub _ _) (fun {i k} h => ?_)
    rw [signs, beam_val, diagonal_apply_ne _ (by rintro rfl; simp at h)]
  · intro i k h
    rw [signs, beam_val, diagonal_apply_ne _ (by rintro rfl; exact lt_irrefl _ h)]
  · rw [matrixGerm_signedTransvection, Units.val_one, mul_one]
    change K.All .tiny ((GeneralLinearGroup.map (glow u) (signedTransvection j a _)).val - _)
    rw [map_signedTransvection, signed, Units.val_mul, ← sub_mul, adjacentTransvection_val, adjacentTransvection_val,
      add_sub_add_left_eq_sub]
    refine LogScale.All.tiny_mul ?_ (signs_sub K a).toMild
    intro i k
    rw [Matrix.sub_apply, single, single, of_apply, of_apply]
    split
    · exact err
    · rw [sub_zero]; exact K.good_zero

open Metric

lemma horizontal {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    Interpolation.Horizontal (fun i => (i.val : ℤ)) (fun z => (adjacentTransvection j (f z)).val) := by
  let E := single j.succ j.castSucc (1 : ℂ)
  have val (x : ℂ) : (adjacentTransvection j x).val = 1 + x • E := by simp [adjacentTransvection_val, E]
  constructor
  · simp only [val]
    exact analyticOnNhd_const.add (h.smul analyticOnNhd_const)
  intro z hz
  have deriv : HasDerivAt (fun t => (adjacentTransvection j (f t)).val) (deriv f z • E) z := by
    simp only [val]
    exact ((h _ hz).differentiableAt.hasDerivAt.smul_const E).const_add 1
  erw [deriv.deriv, Matrix.mul_smul, ← Matrix.coe_units_inv, adjacentTransvection_inv, adjacentTransvection_val,
    Matrix.add_mul, one_mul, single_mul_single_of_ne _ _ _ _ (ne j).symm, add_zero]
  intro i k hh
  rw [Matrix.smul_apply]
  simp only [E, single, of_apply]
  split
  next e =>
    rcases e with ⟨rfl,rfl⟩
    simp at hh
  rw [smul_zero]

lemma lit (hs : IntermediateScale K S) {m} (h : m+d ≤ N)
    (f : I → ℂ → ℂ)
    (hol : ∀ᶠ i in u, AnalyticOnNhd ℂ (f i) (closedBall 0 1))
    (tiny : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, ∀ z ∈ closedBall (0:ℂ) 1,
      ‖f i z‖ ≤ ε * (K.height i * Real.log (K.height i))) :
    Interpolable K.tall S N (fun z => transvectionProfile j m (seqGerm u (fun i => f i (z i)))) := by
  let g (i : I) (z : ℂ) := ((K.height i : ℂ) * Real.log (K.height i))⁻¹ * f i z
  have hb : Interpolation.ShrinkingDisk u (fun i => (i.val : ℤ))
      (fun i z => (adjacentTransvection j (g i z)).val) := by
    constructor
    · filter_upwards [hol] with i hi using horizontal j (analyticOnNhd_const.mul hi)
    intro ε hε
    let E := single j.succ j.castSucc (1 : ℂ)
    let r := ε / (‖E‖ + 1)
    have hr : 0 < r := by unfold r; positivity
    have er : r * ‖E‖ ≤ ε :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by exact zero_le_one)) hr.le).trans
        (div_mul_cancel₀ ε (show ‖E‖ + 1 ≠ 0 by positivity)).le
    filter_upwards [tiny r hr, K.grows.eventually (eventually_gt_atTop 1)] with i ti ki
    intro z hz
    have pos := mul_pos (zero_lt_one.trans ki) (Real.log_pos ki)
    suffices ‖g i z‖ ≤ r by
      rw [adjacentTransvection_val, add_sub_cancel_left, show single j.succ j.castSucc (g i z) = g i z • E by
        simp [E], norm_smul]
      exact (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans er
    dsimp only [g]
    rw [norm_mul, norm_inv, ← Complex.ofReal_mul, Complex.norm_of_nonneg pos.le]
    exact (inv_mul_le_iff₀ pos).mpr (by simpa only [mul_comm _ r] using ti z hz)

  let b : HorizontalDisc u ι := ⟨Fin.val, fun i z => adjacentTransvection j (g i z), hb⟩
  refine coincidentProfile_interpolable hs (fun i => by unfold weights; omega) (fun i => by omega) _ b rfl 1 .one ?_
  intro z
  rw [WeightScale.dress, WeightScale.D, ← map_inv,
    beam_mul_adjacentTransvection j _ (weights_succ ..), map_inv, mul_assoc, inv_mul_cancel, mul_one, one_mul,
    Units.val_inv_eq_inv_val, HorizontalDisc.see]
  exact (linearGerm_adjacentTransvection j u _).symm

/-! ## Measured returns -/

open OAI.NumberTheory.Transcendence.Schanuel.Calibration OAI.Analysis Leakage MatrixModels OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {job : CalibrationProblem p} {s : MeasurementStage job}
variable {L : ℕ} (q : CyclotomicMarking s L)

variable (d) in
abbrev gradedTateProfile (m : ℕ) := arithmeticTateProfile q (weights d m) Fin.val

/-- Marking change for the geometric return y at end a. -/
abbrev move (a : ℕ) (i : s.f.I) (y : ℤ) :=
  fly (signedTransvection j a ((q.χ i)⁻¹.val * (y : R L (s.band i))))

variable [Fact L.Prime] [HasMatrixPermutationModels]

lemma returns (m a : ℕ) (bound : m+d ≤ s.N)
    (x : UltraGerm s.f.V ℂ) (tame : (transvectionProfile j m x).ScaledTame s.K.tall s.S s.N)
    (y : s.f.I → ℤ)
    (err : s.K.Tiny ((-1)^a * seqGerm s.f.V (fun i => (y i : ℂ)) - x)) :
    (s.m.x (transvectionProfile j m x)).relabel (fun i => fly (markingChange q Fin.val i)) =
      (gradedTateProfile d q m).relabel (fun i => move j q a i (y i)) := by
  let g (i : s.f.I) := signedTransvection j a (y i : R L (s.band i))
  have src := coincidentProfile_one_tame s (wt := weights d m) (degree := Fin.val)
    (fun i => by unfold weights; omega) (fun i => by unfold weights; omega) s.K.tall
  have v := s.fits.maps_approximateAction_of_scaled L s.m src tame (arrow j s.m.midscale _ tame _ err)
  have align : LimitState.relabel (fun i => fly (g i)) (s.m.x (coincidentProfile (weights d m) Fin.val 1))
      = s.m.x (transvectionProfile j m x) := by
    refine s.mirrorWidth.relabel_fly_eq_of_length _ (v.congr (.of_forall fun i => ?_)) ?_
    · exact congrArg Units.val (map_signedTransvection j (R := ℤ)
        (S := R L (s.band i)) (Int.castRingHom (R L (s.band i))) a (y i))
    · rw [s.m.lengthDial src, s.m.lengthDial tame]
      exact le_rfl
  have twist := markingChange_quasiAdditiveEquiv q (Fin.val (n := d+1))
  have endMove : s.batch.QuasiAdditiveEquiv (fun i => move j q a i (y i)) := s.mirrorWidth.qiso_fly _
  rw [← align, gradedTateProfile, arithmeticTateProfile, ← LimitState.relabel_trans twist endMove,
    ← LimitState.relabel_trans (s.mirrorWidth.qiso_fly g) twist]
  refine congrArg (LimitState.relabel · _) (funext fun i => ?_)
  change fly _ * fly _ = fly _ * fly _
  rw [← map_mul, ← map_mul, markingChange, beam_mul_signedTransvection]

/-- A disc of transvection profiles specifies a return test when its center is
infinitesimally close to zero and, on the good boundary points, its parameters
are infinitesimally close to signed integers. The corresponding signed transvections
give the return permutations after changing to arithmetic coordinates. -/
theorem returnTest_of_analytic (b : MeasurementData s) [Recenter.Laws]
    (m a : ℕ) (bound : m+d ≤ s.N)
    (f : s.f.I → ℂ → ℂ)
    (hol : ∀ᶠ i in s.f.V, AnalyticOnNhd ℂ (f i) (closedBall 0 1))
    (tiny : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.f.V, ∀ z ∈ closedBall (0:ℂ) 1,
      ‖f i z‖ ≤ ε * (s.K.height i * Real.log (s.K.height i)))
    (start : s.K.Tiny (seqGerm s.f.V (fun i => f i 0)))
    (μ : ∀ i, Mask ((s.words ι).post job.plan (s.f.n i)))
    (ω : ℝ) (bad : ∀ᶠ i in s.f.V, OAI.Analysis.Harmonic.circleMeasure.real (μ i).goodᶜ ≤ ω)
    (edge : ∀ z : s.f.I → Circle, (∀ᶠ i in s.f.V, z i ∈ (μ i).good) →
      ∃ y : s.f.I → ℤ,
        s.K.Tiny (seqGerm s.f.V (fun i => (-1)^a * (y i : ℂ) - f i (z i))) ∧
        ∀ᶠ i in s.f.V, (μ i).perm (z i) = fun r =>
          Equiv.arrowCongr (.refl (Site r)) (move j q a i (y i))) :
    b.ReturnTest (s.wordsBase ι) 1 (gradedTateProfile d q m) (gradedTateProfile d q m) μ ω := by
  have fan := lit j s.m.midscale bound f hol tiny
  refine ⟨bad, _, (b.hasHolomorphicRecordings_of_disc _ (s.m.disc fan)).relabel (markingChange_quasiAdditiveEquiv q Fin.val),
    ?_, fun z good => ?_⟩
  · refine (returns j q m 0 bound _ (fan.tame (still _)) (fun _ => 0) ?_).trans ?_
    · simp only [pow_zero, Int.cast_zero]
      rw [show seqGerm s.f.V (fun _ => (0 : ℂ)) = 0 from rfl, mul_zero, zero_sub]
      exact start.neg
    · simp only [move, Int.cast_zero, mul_zero, signedTransvection_zero, adjacentTransvection_zero, map_one]
      exact LimitState.relabel_refl _
  · obtain ⟨y,e,k⟩ := edge z good
    exact ⟨fun i => move j q a i (y i), s.mirrorWidth.qiso_fly _,
      returns j q m a bound _ (fan.tame (rim z)) y e, k⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Transvection
