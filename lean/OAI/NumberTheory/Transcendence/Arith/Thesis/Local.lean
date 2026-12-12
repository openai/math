module

public import OAI.NumberTheory.Transcendence.Arith.Place.Approx
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Local Fourier data

The additive character ψ (positive sign at infinity), module and Haar measures,
Fourier with negative sign and self-dual normalization, and test functions.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Thesis

def phase : AddChar ℝ ℂ where
  toFun x := Real.fourierChar x
  map_zero_eq_one' := by simp
  map_add_eq_mul' _ _ := by rw [AddChar.map_add_eq_mul]; rfl

lemma phase_def (x : ℝ) : phase x = Complex.exp ((2 * Real.pi * x : ℝ) * (Complex.I : ℂ)) :=
  Real.fourierChar_apply x

@[fun_prop] lemma continuous_phase : Continuous phase := by
  simp_rw [show (phase : ℝ → ℂ) = _ from funext phase_def]
  fun_prop

@[simp] lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Circle.norm_coe _

lemma phase_eq_one (x : ℝ) : phase x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [phase_def, Complex.exp_eq_one_iff]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine exists_congr fun n => ?_
  rw [← mul_assoc _ _ Complex.I, mul_left_inj' Complex.I_ne_zero,
    mul_comm (n:ℂ), mul_right_inj' (mul_ne_zero (by norm_num) hπ)]
  exact_mod_cast Iff.rfl

@[simp] lemma phase_ne_zero (x : ℝ) : phase x ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

def Congruent (y : K) (x : ∀ v : FinPlace K, (Place.fin v).Completion) : Prop :=
  ∀ w, ‖algebraMap K _ y - x w‖ ≤ 1

variable {y z : K} {x x' : ∀ v : FinPlace K, (Place.fin v).Completion}

lemma Congruent.add (h : Congruent y x) (h' : Congruent z x') :
    Congruent (y+z) (x+x') := fun w => by
  rw [Pi.add_apply, map_add, add_sub_add_comm]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h w) (h' w))

lemma Congruent.neg (h : Congruent y x) : Congruent (-y) (-x) := fun w => by
  rw [Pi.neg_apply, map_neg, ← neg_sub', norm_neg]
  exact h w

lemma Congruent.sub (h : Congruent y x) (h' : Congruent z x') :
    Congruent (y-z) (x-x') :=
  by rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

lemma Congruent.phase_eq (h : Congruent y x) (h' : Congruent z x) :
    phase (-(Algebra.trace ℚ K y:ℝ)) = phase (-(Algebra.trace ℚ K z:ℝ)) := by
  have d := h'.sub h
  rw [sub_self] at d
  have hd : IsIntegral ℤ (z-y) := (FinPlace.isIntegral_iff _).mpr fun v => by simpa [-map_sub] using d v
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hd)
  rw [← div_eq_one_iff_eq (phase_ne_zero _), ← AddChar.map_sub_eq_div, phase_eq_one]
  refine ⟨n, ?_⟩
  rw [neg_sub_neg, ← Rat.cast_sub, ← map_sub, ← hn]
  simp

lemma exists_congruent (x : ∀ v : FinPlace K, (Place.fin v).Completion)
    (h : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1) :
    ∃ y, Congruent y x :=
  FinPlace.strong_approx _ h (R := fun _ => 1) (fun _ => zero_lt_one) (by simp)

variable (v : FinPlace K)

theorem exists_representative (x : (Place.fin v).Completion) :
    ∃ y : K, Congruent y (Pi.single v x) :=
  exists_congruent _
    (by filter_upwards [eventually_cofinite_ne v] with w hw; simp [hw])

def psiFin (x : (Place.fin v).Completion) : ℂ :=
  phase (-(Algebra.trace ℚ K (exists_representative v x).choose : ℝ))

lemma psiFin_eq (x : (Place.fin v).Completion) (h : Congruent y (Pi.single v x)) :
    psiFin v x = phase (-(Algebra.trace ℚ K y : ℝ)) :=
  Congruent.phase_eq (exists_representative v x).choose_spec h

lemma psiFin_eq_one (x : (Place.fin v).Completion) (h : ‖x‖ ≤ 1) :
    psiFin v x = 1 := by
  rw [psiFin_eq v x (y := 0)]
  · simp
  intro w
  by_cases hw : w = v
  · subst w; simpa
  simp [hw]

lemma psiFin_add (x x' : (Place.fin v).Completion) :
    psiFin v (x+x') = psiFin v x * psiFin v x' := by
  obtain ⟨y, hy⟩ := exists_representative v x
  obtain ⟨z, hz⟩ := exists_representative v x'
  rw [psiFin_eq v x hy, psiFin_eq v x' hz, psiFin_eq (y := y+z)]
  · rw [map_add,Rat.cast_add,neg_add,phase.map_add_eq_mul]
  rw [Pi.single_add]; exact hy.add hz

end Thesis
open Thesis

namespace Place

variable (v : Place K)

def Infinity.localTrace (w : InfinitePlace K) : (inf w).Completion →+ ℝ where
  toFun x := (w.mult : ℝ) * (Infinity.embedding w x).re
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]

@[fun_prop] lemma Infinity.continuous_localTrace (w : InfinitePlace K) :
    Continuous (localTrace w) :=
  continuous_const.mul (Complex.continuous_re.comp (isometry_embedding w).continuous)

/-- Standard local additive character (archimedean positive sign).
At finite places this is defined using global approximation. -/
def psi : AddChar v.Completion ℂ :=
  match v with
  | .inf w => phase.compAddMonoidHom (Infinity.localTrace w)
  | .fin w => ⟨psiFin w, psiFin_eq_one w 0 (by simp), psiFin_add w⟩

lemma psi_inf (w : InfinitePlace K) (x) :
    (inf w).psi x = phase (Infinity.localTrace w x) := rfl

lemma psi_inf_real {w : InfinitePlace K} (hw : w.IsReal) (x) :
    (inf w).psi x = phase (Infinity.equivReal hw x) := by
  rw [psi_inf]
  congr 1
  change _ * (Infinity.embedding w x).re = _
  rw [← Infinity.coe_equivReal hw, Complex.ofReal_re]
  simp [InfinitePlace.mult, hw]

lemma psi_fin_eq_one (w : FinPlace K) (x : (fin w).Completion) (hx : ‖x‖ ≤ 1) :
    (fin w).psi x = 1 :=
  psiFin_eq_one w x hx

@[simp] lemma norm_psi (x) : ‖v.psi x‖ = 1 := by
  cases v <;> exact norm_phase _

@[simp] lemma psi_ne_zero (x) : v.psi x ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

lemma locallyConstant_psi_fin (w : FinPlace K) : IsLocallyConstant (fin w).psi := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  rw [← div_eq_one_iff_eq (psi_ne_zero _ _), ← AddChar.map_sub_eq_div]
  exact psi_fin_eq_one _ _ (le_of_lt (by rwa [← dist_eq_norm]))

@[fun_prop] lemma continuous_psi : Continuous v.psi := by
  cases v with
  | inf w => exact continuous_phase.comp (Infinity.continuous_localTrace w)
  | fin w => exact (locallyConstant_psi_fin w).continuous

instance : MeasurableSpace v.Completion := borel _
instance : BorelSpace v.Completion := ⟨rfl⟩

lemma unitsBorelSpace (F : Type*) [GroupWithZero F] [TopologicalSpace F] [ContinuousInv₀ F]
    [MeasurableSpace F] [BorelSpace F] : BorelSpace Fˣ := by
  constructor
  change MeasurableSpace.comap Units.val ‹MeasurableSpace F› = _
  rw [BorelSpace.measurable_eq (α := F), ← borel_comap, ← Units.isEmbedding_val₀.eq_induced]

instance : BorelSpace v.Completionˣ := unitsBorelSpace _

/-- Absolute module, with local-degree exponent. -/
def moduleCharacter : v.Completion →*₀ ℝ where
  toFun x := ‖x‖ ^ v.deg
  map_mul' _ _ := by rw [norm_mul, mul_pow]
  map_one' := by simp
  map_zero' := by simp [v.deg_pos.ne']

lemma moduleCharacter_def (x) : v.moduleCharacter x = ‖x‖ ^ v.deg := rfl

lemma moduleCharacter_nonneg (x) : 0 ≤ v.moduleCharacter x := by
  rw [moduleCharacter_def]; positivity

lemma moduleCharacter_pos (x : v.Completionˣ) : 0 < v.moduleCharacter x := by
  rw [moduleCharacter_def]; exact pow_pos (norm_pos_iff.mpr x.ne_zero) _

@[fun_prop] lemma continuous_moduleCharacter : Continuous v.moduleCharacter :=
  continuous_norm.pow _

/-- Annihilator of the unit ball. -/
def dualBall : Set v.Completion :=
  {x | ∀ y : v.Completion, ‖y‖ ≤ 1 → v.psi (x*y) = 1}

/-- Fallback to one if a normalization is not positive.
This guard allows Haar measures to be defined before the nondegeneracy proof. -/
def positiveOrOne (x : ℝ) : ℝ :=
  if 0 < x then x else 1

lemma positiveOrOne_pos (x : ℝ) : 0 < positiveOrOne x := by
  unfold positiveOrOne
  split <;> simp [*]

def finDx : Measure v.Completion :=
  let μ : Measure v.Completion := Measure.addHaar
  let c := (Real.sqrt (μ.real (Metric.closedBall 0 1) * μ.real v.dualBall))⁻¹
  ENNReal.ofReal (positiveOrOne c) • μ

/-- Self-dual additive Haar measure. -/
def dx : Measure v.Completion :=
  match v with
  | .fin w => (fin w).finDx
  | .inf w =>
    if h : w.IsReal then
      Measure.map (Infinity.equivReal h).symm volume
    else
      Measure.map (Infinity.equivComplex (InfinitePlace.not_isReal_iff_isComplex.mp h)).symm
        ((2 : ENNReal) • volume)

lemma dx_real {w : InfinitePlace K} (h : w.IsReal) :
    (inf w).dx = Measure.map (Infinity.equivReal h).symm volume := by
  simp [dx, h]

lemma dx_complex {w : InfinitePlace K} (h : w.IsComplex) :
    (inf w).dx = Measure.map (Infinity.equivComplex h).symm ((2 : ENNReal) • volume) := by
  simp [dx, show ¬w.IsReal from InfinitePlace.not_isReal_iff_isComplex.mpr h]

instance : Measure.IsAddHaarMeasure v.dx := by
  cases v with
  | fin w =>
    rw [dx]
    unfold finDx
    apply Measure.IsAddHaarMeasure.smul
    · exact (ENNReal.ofReal_pos.mpr (positiveOrOne_pos _)).ne'
    · exact ENNReal.ofReal_ne_top
  | inf w =>
    by_cases h : w.IsReal
    · rw [dx_real h]
      let e := (Infinity.equivReal h).symm.toLinearEquiv.toContinuousLinearEquiv
      exact Measure.isAddHaarMeasure_map volume e.toLinearMap.toAddMonoidHom
        e.continuous e.surjective e.toHomeomorph.map_cocompact.le
    · have h' := InfinitePlace.not_isReal_iff_isComplex.mp h
      rw [dx_complex h']
      let e := (Infinity.equivComplex h').symm.toLinearEquiv.toContinuousLinearEquiv
      have : Measure.IsAddHaarMeasure ((2 : ENNReal) • (volume : Measure ℂ)) :=
        Measure.IsAddHaarMeasure.smul _ (by norm_num) (by simp)
      exact Measure.isAddHaarMeasure_map ((2 : ENNReal) • volume) e.toLinearMap.toAddMonoidHom
        e.continuous e.surjective e.toHomeomorph.map_cocompact.le

def densityDmul : Measure v.Completionˣ :=
  (Measure.comap Units.val v.dx).withDensity
    (fun x => ENNReal.ofReal ((v.moduleCharacter x)⁻¹))

/-- Multiplicative Haar measure: at finite places the compact open units have volume
one; at infinite places use dx divided by module. (The definition includes a fallback
until we prove this is Haar.) -/
def dmul : Measure v.Completionˣ :=
  if v.IsInf then
    if Measure.IsHaarMeasure v.densityDmul then v.densityDmul else Measure.haar
  else
    let μ : Measure v.Completionˣ := Measure.haar
    let c := (μ.real {x : v.Completionˣ | ‖x.val‖ = 1})⁻¹
    ENNReal.ofReal (positiveOrOne c) • μ

instance : Measure.IsHaarMeasure v.dmul := by
  unfold dmul
  split
  · split <;> infer_instance
  · apply Measure.IsHaarMeasure.smul
    · exact (ENNReal.ofReal_pos.mpr (positiveOrOne_pos _)).ne'
    · exact ENNReal.ofReal_ne_top

/-- Fourier transform, negative sign. -/
def fourier (f : v.Completion → ℂ) (x : v.Completion) : ℂ :=
  ∫ y, f y * v.psi (-(x * y)) ∂v.dx

/-- Local test function. -/
def Test : (v.Completion → ℂ) → Prop :=
  match v with
  | .fin _ => fun f => IsLocallyConstant f ∧ HasCompactSupport f
  | .inf w => fun f => ∃ g : SchwartzMap (inf w).Completion ℂ, (g : _ → ℂ) = f

/-- Standard test at finite places. -/
def basic : v.Completion → ℂ :=
  {x | ‖x‖ ≤ 1}.indicator (fun _ => 1)

lemma test_zero : v.Test (fun _ => 0) := by
  cases v with
  | inf w => exact ⟨0,rfl⟩
  | fin w => exact ⟨.const 0, .zero⟩

variable {v} {f g : v.Completion → ℂ}

lemma Test.add (hf : v.Test f) (hg : v.Test g) : v.Test (fun x => f x + g x) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    obtain ⟨g,rfl⟩ := hg
    exact ⟨f+g,rfl⟩
  | fin w => exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩

lemma Test.const_mul (hf : v.Test f) (z : ℂ) : v.Test (fun x => z * f x) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact ⟨z • f,rfl⟩
  | fin w =>
    exact ⟨hf.1.comp (z * ·), hf.2.mul_left (f := fun _ => z)⟩

lemma Test.continuous (hf : v.Test f) : Continuous f := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact f.continuous
  | fin w => exact hf.1.continuous

lemma Test.integrable (hf : v.Test f) : Integrable f v.dx := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact f.integrable
  | fin w => exact hf.continuous.integrable_of_hasCompactSupport hf.2

lemma Test.dilate (hf : v.Test f) (a : v.Completionˣ) :
    v.Test (fun x => f (a * x)) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    let e := ((LinearEquiv.smulOfUnit (M := (inf w).Completion) a).restrictScalars ℝ).toContinuousLinearEquiv
    exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e f, rfl⟩
  | fin w =>
    let e := Homeomorph.mulLeft₀ _ a.ne_zero
    exact ⟨hf.1.comp_continuous e.continuous, hf.2.comp_homeomorph e⟩

lemma test_indicator {w : FinPlace K} {s : Set (fin w).Completion}
    (hc : IsCompact s) (ho : IsOpen s) (z : ℂ) :
    (fin w).Test (s.indicator (fun _ => z)) := by
  refine ⟨?_, .of_support_subset_isCompact hc support_indicator_subset⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ s
  · filter_upwards [ho.mem_nhds hx] with y hy
    simp [hx,hy]
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy
  simp [hx, show y ∉ s from hy]

lemma test_basic (w : FinPlace K) : (fin w).Test (fin w).basic := by
  rw [basic, show {x : (fin w).Completion | ‖x‖ ≤ 1} = Metric.closedBall 0 1 by
    ext; simp]
  exact test_indicator (isCompact_closedBall ..)
    (IsUltrametricDist.isClopen_closedBall _ one_ne_zero).isOpen _

lemma Test.norm_decay (hf : v.Test f) (n : ℕ) :
    ∃ C, ∀ x, ‖x‖ ^ n * ‖f x‖ ≤ C := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    simpa using! f.decay' n 0
  | fin w =>
    let g (x : (fin w).Completion) := ‖x‖ ^ n
    have h : HasCompactSupport (fun x => g x * ‖f x‖) :=
      hf.2.norm.mul_left (f := g)
    obtain ⟨C,hC⟩ := h.exists_bound_of_continuous
      ((continuous_norm.pow _).mul hf.continuous.norm)
    exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

lemma Test.decay (hf : v.Test f) (n : ℕ) :
    ∃ C, 0 < C ∧ ∀ x, max 1 (v.moduleCharacter x) ^ n * ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hf.norm_decay (v.deg*n)
  obtain ⟨D,hD⟩ := hf.norm_decay 0
  refine ⟨max 1 (max C D), lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x => ?_⟩
  refine le_trans ?_ (le_max_right ..)
  rcases le_total 1 (v.moduleCharacter x) with h|h
  · rw [max_eq_right h, moduleCharacter_def, ← pow_mul]
    exact (hC x).trans (le_max_left ..)
  · rw [max_eq_left h]
    refine le_trans ?_ (le_max_right ..)
    simpa using hD x

lemma basic_eq_one (x : v.Completion) (hx : ‖x‖ ≤ 1) : v.basic x = 1 :=
  indicator_of_mem (s := {x : v.Completion | ‖x‖ ≤ 1}) hx _

lemma basic_dilate (a : v.Completion) (ha : ‖a‖ = 1) (x) :
    v.basic (a*x) = v.basic x := by
  simp only [basic, indicator, mem_ofPred, norm_mul, ha, one_mul]

lemma basic_decay (n : ℕ) (x : v.Completion) :
    max 1 (v.moduleCharacter x) ^ n * ‖v.basic x‖ ≤ 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [moduleCharacter_def, max_eq_left (pow_le_one₀ (norm_nonneg x) hx), basic_eq_one x hx]
    simp
  simp [basic,hx]

end Place
end OAI.NumberTheory.Transcendence.Arith
