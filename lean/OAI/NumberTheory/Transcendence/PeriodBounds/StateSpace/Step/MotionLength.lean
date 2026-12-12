module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tick
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionIntegralShift

/-!
# Length character via a singleton shift
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Gain

local notation "b" => Digit.val

def gate (s : ℝ) : Matrix Unit Unit ℝ := (Real.exp s) • 1

lemma gate_add (s r : ℝ) : gate (s+r) = gate s * gate r := by
  simp [gate, Real.exp_add, ← mul_smul, mul_comm]
lemma det (s : ℝ) : (gate s).det = Real.exp s := by simp [gate]
lemma ne (s : ℝ) : (gate s).det ≠ 0 := by rw [det]; positivity
lemma log_gate (s : ℝ) : Real.log ‖(gate s).det‖ = s := by rw [det]; simp

lemma continuous_gate : Continuous gate :=
  Real.continuous_exp.smul continuous_const

variable [Digit]

lemma gate_one : gate (Real.log b) = tickDiag 1 := by
  ext ⟨⟩ ⟨⟩
  have := Digit.prime.pos
  simp [gate, tickDiag, Real.exp_log (show (0:ℝ) < b by positivity)]

variable {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

section
variable [CoreFacts] [AmbientSpace.AmbientFacts] [TickFacts] [GLBase]

lemma gate_step {x : StateSpace A t Unit} (hx : x.Localized) :
    (x.act (gate (Real.log b))).length = x.length - t.width * Real.log b := by
  rw [gate_one]
  let y := x.act (tickDiag 1)
  obtain ⟨a, ha⟩ : y.Localized := GLBase.localized_act hx (tickDiag_det 1)
  obtain ⟨w, hw⟩ := length_rate (ι := Unit) a default
  let B := fun n => radial (ι := Unit) (n+1)
  let C := fun n => (B n).shift 1
  have ly : Tendsto (fun n => (C n).len t (y.restrict (C n))) atTop (𝓝 y.length) := by
    refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => dist_nonneg)
      ?_ w.tendsto_fee
    filter_upwards [w.ready_eventually 1, eventually_ge_atTop 2] with n h h'
    rw [Real.dist_eq]
    refine (hw ha h (fun i => ?_) (fun i => ?_)).1
    all_goals simp [B, C, Region.le_iff]; try omega
  have hp (n) : (C n).len t ((C n).steps A t 1) = -(t.width * Real.log b) := by
    rw [← AmbientSpace.length_embed (fun i => ?_) (fun i => ?_),
      ← AmbientSpace.steps_embed 1 (fun i => ?_) (fun i => ?_), AmbientSpace.length_steps]
    · simp
    all_goals simp [B, C, DigitBand.lo, DigitBand.hi]
    all_goals omega
  have lx : Tendsto (fun n => (B n).len t (x.restrict (B n))) atTop (𝓝 x.length) :=
    (tendsto_length hx).comp (tendsto_add_atTop_nat 1)
  rw [sub_eq_add_neg]
  refine tendsto_nhds_unique ly ((lx.add_const _).congr fun n => ?_)
  have hs : run ((B n).slide 1).toEquiv ((B n).step A t 0) = (C n).steps A t 1 := by
    simpa only [zero_add] using! (B n).steps_shift (A := A) 1 t 0
  have ht : y.restrict (C n) = _ := TickFacts.restrict_ticks 1 (B n) x
  rw [ht, ← hp n, ← hs, DigitBand.len, DigitBand.len, DigitBand.len,
    A.length_run, A.length_run]
  ring

end

def price (y : StateSpace A t Unit) (s : ℝ) :=
  y.length - (y.act (gate (-s))).length

variable {y : StateSpace A t Unit} [CoreFacts] [GLBase]

lemma price_continuous (hy : y.Localized) : Continuous (price y) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  let e r := gate (-r)
  have ce : Continuous e := continuous_gate.comp continuous_neg
  obtain ⟨K, hK, h⟩ := exists_compact_mem_nhds s
  obtain ⟨a, ha⟩ := hy
  obtain ⟨d, hd⟩ := GLBase.compact t.width a (s := e '' K)
    (by rintro _ ⟨r,-,rfl⟩; exact ne _) (hK.image ce)
  have c : ContinuousOn (fun r => (y.act (e r)).length) K :=
    (continuousOn_length d 1).comp (fun _ _ =>
      ((GLBase.continuousAt_act _ (ne _)).comp
        (ce.continuousAt.prodMk_nhds continuousAt_const)).continuousWithinAt)
      (fun r hr => hd le_rfl ha _ ⟨_, hr, rfl⟩)
  exact continuousAt_const.sub (c.continuousAt h)

variable [TensorFacts]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [CoreFacts] in
lemma gain (hy : y.Localized)
    {x : StateSpace A t ι} (hx : x.Localized) {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) :
    (x.act g).length = x.length + price y (Real.log ‖g.det‖) := by
  have h : |(Matrix.fromBlocks g 0 0 (gate (-Real.log ‖g.det‖))).det| = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, det, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hg),
      abs_mul, abs_inv, abs_norm, Real.norm_eq_abs, mul_inv_cancel₀ (abs_ne_zero.mpr hg)]
  have r := GLBase.len_unit h (localized_tensor hx hy)
  rw [GLBase.act_tensor hg (ne _), length_tensor (GLBase.localized_act hx hg)
    (GLBase.localized_act hy (ne _)), length_tensor hx hy] at r
  rw [price]
  linarith only [r]

omit [CoreFacts] in
lemma gain_gate (hy : y.Localized) {x : StateSpace A t Unit} (hx : x.Localized) (s : ℝ) :
    (x.act (gate s)).length = x.length + price y s := by
  rw [gain hy hx (ne _), log_gate]

variable [AmbientSpace.AmbientFacts] [TickFacts]

lemma price_eq (hy : y.Localized) (s : ℝ) : price y s = -(t.width * s) := by
  have add (r s) : price y (r+s) = price y r + price y s := by
    apply add_left_cancel (a := y.length)
    rw [← gain_gate hy hy, gate_add, GLBase.act_mul (ne _) (ne _),
      gain_gate hy (GLBase.localized_act hy (ne _)), gain_gate hy hy]
    ring
  let f : ℝ →+ ℝ :=
    { toFun := price y
      map_zero' := by simpa using add 0 0
      map_add' := add }
  have h : f (Real.log b) = -(t.width * Real.log b) :=
    add_left_cancel ((gain_gate hy hy _).symm.trans (gate_step hy) |>.trans (sub_eq_add_neg ..))
  have n : Real.log b ≠ 0 := (Real.log_pos (by exact_mod_cast Digit.prime.one_lt)).ne'
  have r := map_real_smul f (price_continuous hy) (s / Real.log b) (Real.log b)
  rw [smul_eq_mul, smul_eq_mul, div_mul_cancel₀ s n, h] at r
  refine r.trans ?_
  field_simp

lemma length_act {x : StateSpace A t ι} (hx : x.Localized) {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) :
    (x.act g).length = x.length - t.width * Real.log ‖g.det‖ := by
  obtain ⟨y, hy⟩ := (dense_localized (A := A) (t := t) (ι := Unit)).nonempty
  rw [gain hy hx hg, price_eq hy, sub_eq_add_neg]

end Gain

theorem ActLaw.of_prerequisites [CoreFacts] [AmbientSpace.AmbientFacts] [TickFacts] [GLBase]
    [TensorFacts] : ActLaw where
  act_one := GLBase.act_one
  act_mul := GLBase.act_mul
  isometry_act := GLBase.isometry_act
  wMap_act := GLBase.wMap_act
  continuousAt_act := GLBase.continuousAt_act
  localized_act := GLBase.localized_act
  length_act := Gain.length_act
  act_perm := GLBase.act_perm
  act_positive_scalar := GLBase.act_positive_scalar

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
