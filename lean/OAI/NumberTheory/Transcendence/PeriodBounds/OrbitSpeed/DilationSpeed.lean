module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitDisplacement
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.UnitaryMatrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws

/-!
# Speeds along dilations and shears
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open Filter
open scoped ENNReal Topology Matrix.Norms.Frobenius ComplexConjugate

section dilation

variable [Digit] {A : Arena} {t : Therm} {a : ComplexState A t Unit} {B C : ℝ}

lemma DilationSpeedBound.mono (h : DilationSpeedBound a B) (le : B ≤ C) : DilationSpeedBound a C :=
  ⟨h.1.trans le, fun s => (h.2 s).trans (by gcongr)⟩

variable [A.FlagInterpolation] [A.Fold] [StateLaws]

lemma dial_iff (h : 0 ≤ B) : DilationSpeedBound a B ↔ speed a ≤ ENNReal.ofReal B :=
  (and_iff_right h).trans (rate_le (f := fun s => dist (a.dial s) a)
    (by simp [StateSpace.dial_zero]) h).symm

lemma bound_speed (h : speed a ≠ ⊤) : DilationSpeedBound a (speed a).toReal :=
  (dial_iff ENNReal.toReal_nonneg).mpr (ENNReal.ofReal_toReal h).ge

lemma DilationSpeedBound.bound_ne_top (h : DilationSpeedBound a B) : speed a ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((dial_iff h.1).mp h)

lemma DilationSpeedBound.speed_le (h : DilationSpeedBound a B) : (speed a).toReal ≤ B :=
  ENNReal.toReal_le_of_le_ofReal h.1 ((dial_iff h.1).mp h)

lemma dial_sep (a : ComplexState A t Unit) (s r : ℝ) :
    dist (a.dial s) (a.dial r) = dist (a.dial (s-r)) a := by
  rw [← (StateSpace.isometry_dial (-r)).dist_eq, ← StateSpace.dial_add, ← StateSpace.dial_add,
    neg_add_cancel, StateSpace.dial_zero, add_comm, ← sub_eq_add_neg]

lemma DilationSpeedBound.dist (h : DilationSpeedBound a B) (s r : ℝ) :
    dist (a.dial s) (a.dial r) ≤ B * |s-r| := by
  rw [dial_sep]; exact h.2 _

lemma speed_dial (a : ComplexState A t Unit) (s : ℝ) : speed (a.dial s) = speed a := by
  simp only [speed, ← StateSpace.dial_add, dial_sep, add_sub_cancel_right]

lemma speed_limit (a : ComplexState A t Unit) :
    Tendsto (fun s => ENNReal.ofReal (dist (a.dial s) a / |s|))
      (𝓝[≠] (0:ℝ)) (𝓝 (speed a)) := by
  refine rate_limit (f := fun s => dist (a.dial s) a) ((StateSpace.continuous_dial.comp
    (continuous_id.prodMk continuous_const)).dist continuous_const) (by simp [StateSpace.dial_zero]) ?_ ?_
  · intro s r h
    rcases abs_eq_abs.mp h with rfl | rfl
    · rfl
    · simpa [StateSpace.dial_zero,dist_comm] using (dial_sep a 0 r).symm
  · intro s r
    exact (dist_triangle _ (a.dial r) _).trans (by rw [dial_sep, add_sub_cancel_right])

lemma local_dial (ha : a.Maxwell) (hl : a.Localized) :
    DilationSpeedBound a (100 * t.width) := by
  have hw : 0 ≤ t.width := sub_nonneg.mpr t.le
  refine ⟨by positivity, fun s => ?_⟩
  rw [dist_comm]
  apply (StateSpace.RMaxwell.dist_dial ha.real hl s).trans
  simp
  rw [mul_right_comm 16]
  have : 16 * Real.sqrt 2 ≤ 100 := by
    rw [← le_div_iff₀' (by norm_num : (0:ℝ)<16), Real.sqrt_le_iff]; norm_num
  gcongr
  exact min_le_left ..

end dilation

open Matrix

/-! ## Shear matrices -/

lemma upper_two (z : ℂ) : upper z = twoByTwo 1 z 0 1 := by ext (_|_) (_|_) <;> rfl
lemma lower_two (z : ℂ) : lower z = twoByTwo 1 0 z 1 := by ext (_|_) (_|_) <;> rfl
lemma upper_det (z : ℂ) : (upper z).det = 1 := by rw [upper_two, two_det]; simp
lemma lower_det (z : ℂ) : (lower z).det = 1 := by rw [lower_two, two_det]; simp
lemma vet_upper (z : ℂ) : (upper z).det ≠ 0 := by rw [upper_det]; simp
lemma vet_lower (z : ℂ) : (lower z).det ≠ 0 := by rw [lower_det]; simp
lemma upper_zero : upper 0 = 1 := by rw [upper_two, two_one]
lemma upper_add (z w : ℂ) : upper (z + w) = upper z * upper w := by
  simp [upper_two, two_mul, add_comm]

lemma upper_single (z : ℂ) : upper z = 1 + single false true z := by
  ext (_|_) (_|_) : 2 <;> simp [upper]
lemma lower_single (z : ℂ) : lower z = 1 + single true false z := by
  ext (_|_) (_|_) : 2 <;> simp [lower,upper]

lemma upper_inv (z : ℂ) : (upper z)⁻¹ = upper (-z) :=
  inv_eq_right_inv (by rw [← upper_add,add_neg_cancel,upper_zero])

lemma lower_inv (z : ℂ) : (lower z)⁻¹ = lower (-z) := by
  rw [lower, ← transpose_nonsing_inv, upper_inv, lower]

lemma upper_cont : Continuous upper := by
  simp_rw [show upper = fun z => 1 + Matrix.single false true z from funext upper_single]
  exact continuous_const.add (singleLinearMap ℂ (α := ℂ) false true).continuous_of_finiteDimensional

open NormedSpace

lemma shear_exp {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hne : i ≠ j) (z : ℂ) :
    exp (single i j z) = 1 + single i j z :=
  MExp.exp_of_square_zero (by simp [hne.symm])

lemma upper_exp (s : ℝ) (z : ℂ) :
    exp (s • single false true z) = upper (s • z) := by
  rw [smul_single, shear_exp (by decide), upper_single]

/-! ## Shear speed -/

variable [Digit] {A : Arena} {t : Therm} {a b : ComplexState A t Unit} {B C : ℝ}

lemma shear_mono (h : ShearBound a b B) (le : B ≤ C) : ShearBound a b C :=
  ⟨h.1.trans le, fun s => (h.2 s).trans (by gcongr)⟩

lemma shear_thrust :
    ShearBound a b B ↔ 0 ≤ B ∧ ∀ z, OrbitDisplacementBound (pair a b) (single false true z) (B * ‖z‖) := by
  apply and_congr_right; intro _
  constructor
  · intro h z s; rw [upper_exp]
    exact (h _).trans (by rw [norm_smul,Real.norm_eq_abs,mul_left_comm])
  · intro h z
    have := h z 1
    rwa [upper_exp, one_smul, abs_one, one_mul] at this

omit [Digit] in
lemma single_norm {ι : Type} [Fintype ι] [DecidableEq ι]
    (i j : ι) (z : ℂ) :
    ‖single i j z‖ = ‖z‖ := by
  simp [frobenius_norm_def, single_apply, ite_and, apply_ite norm, ite_pow, Finset.sum_ite_irrel]
  rw [← one_div, ← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)]

variable [A.FlagInterpolation] [A.Fold] [StateLaws]

lemma move_zero : move a b 0 = 0 := by simp [move,upper_zero,StateSpace.wire_one]

lemma shear_iff (h : 0 ≤ B) :
    ShearBound a b B ↔ shearSpeed a b ≤ ENNReal.ofReal B :=
  (and_iff_right h).trans (rate_le move_zero h).symm

lemma shear_rate
    (radial : ∀ z w, ‖z‖ = ‖w‖ → move a b z = move a b w) :
    Tendsto (fun z => ENNReal.ofReal (move a b z / ‖z‖))
      (𝓝[≠] (0 : ℂ)) (𝓝 (shearSpeed a b)) := by
  apply rate_limit _ move_zero radial
  · intro z w; simp only [move, upper_add]
    exact sway_mul (vet_upper z) (vet_upper w)
  · exact continuous_iff_continuousAt.mpr fun z =>
      (sway_cont (vet_upper z)).comp upper_cont.continuousAt

lemma pair_shear (h : OrbitBound (pair a b) B) : ShearBound a b B :=
  shear_thrust.mpr ⟨h.1, fun z =>
    by simpa [single_norm] using (orbit_iff.mp h).2 (single false true z)⟩

/-! ## One-wire thrust and speed -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Digit] [StateLaws] in
lemma scalar_exp (z : ℂ) : exp (z • (1 : Matrix ι ι ℂ)) = z.exp • 1 := by
  rw [Complex.exp_eq_exp_ℂ, Algebra.smul_def, mul_one,
    Algebra.smul_def, mul_one, algebraMap_exp_comm]
  rfl

lemma dial_path (x : ComplexState A t ι) (s : ℝ) :
    x.wire (exp (s • (1 : Matrix ι ι ℂ))) = x.dial (-s) := by
  rw [← Complex.coe_smul, scalar_exp, ← Complex.ofReal_exp, StateSpace.wire_positive_scalar]

lemma dial_thrust (h : 0 ≤ B) :
    DilationSpeedBound a B ↔ OrbitDisplacementBound a 1 B := by
  simp only [DilationSpeedBound, h, true_and, OrbitDisplacementBound, sway, dial_path]
  exact ⟨fun hh s => by simpa [mul_comm] using hh (-s), fun hh s => by simpa [mul_comm] using hh (-s)⟩

lemma scalar_path (ha : a.Maxwell) (z : ℂ) :
    a.wire (exp (z • 1)) = a.dial (-z.re) := by
  rw [scalar_exp, ha.wire_scalar z.exp_ne_zero,Complex.norm_exp,Real.log_exp]

lemma DilationSpeedBound.scalar (h : DilationSpeedBound a B) (ha : a.Maxwell) (z : ℂ) :
    OrbitDisplacementBound a (z • 1) (B * ‖z‖) := by
  intro s
  rw [sway, ← smul_assoc, scalar_path ha]
  refine (h.2 _).trans ?_
  rw [abs_neg,mul_left_comm |s|]
  exact mul_le_mul_of_nonneg_left ((s • z).abs_re_le_norm.trans (by rw [norm_smul,Real.norm_eq_abs])) h.1

lemma node_dial (h : OrbitBound a B) : DilationSpeedBound a B := by
  refine (dial_thrust h.1).mpr ?_
  have e : (1 : Matrix Unit Unit ℂ) = single () () 1 := by ext ⟨⟩ ⟨⟩; simp
  simpa [e,single_norm] using (orbit_iff.mp h).2 1

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
