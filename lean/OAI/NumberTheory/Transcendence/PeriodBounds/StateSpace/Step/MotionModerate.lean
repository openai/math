module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.TickClose
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionIntegralShift
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Grade
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Decay
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitIndices

/-!
# Moderately large matrices

Instead of SVD we use the idea of OAI.NumberTheory.Transcendence.Schanuel.Pad.Blow
(Whitehead identity); convenient variant with three turns
each of the shape of TensorArrays.Cast's screen. A turn at exponential
scale is composed out of two shifts and a turn bounded in GL.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

theorem tick_error [TickFacts] [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : StateSpace A t ι) (c : ι → ℤ) {B C : DigitBand ι} (e : C = B.shift c) :
    dist (x.act (tickDiag c)).val (AmbientSpace.embed t ((x.act (tickDiag c)).restrict C)) =
      dist x.val (AmbientSpace.embed t (x.restrict B)) := by
  subst C
  rw [tickDiag, TickFacts.restrict_ticks, dist_comm]
  exact (TickFacts.dist_stage c x _).trans (dist_comm ..)

theorem TickCloseFacts.of_prerequisites [CoreFacts] [TickFacts] : TickCloseFacts where
  shift_close a K := by
    apply Eventually.exists (f := atTop)
    filter_upwards [a.wait 2 (by decide), Bond.ample (2*K),
      (a.decay_fee.half.const_mul 2).major] with b hr hp he A _ _ t S x hx c hc n hn
    refine ⟨_, caps_restrict (radial n) (x.act (tickDiag c)), ?_⟩
    rw [tick_error _ _ (DigitBand.shift_neg c _).symm]
    refine (close_dist hx (hr hn) ?_).trans (he n)
    intro i
    simp only [Region.le_iff, DigitBand.shift_apply, Pi.neg_apply, radial_apply,
      Region.shift_lo, Region.shift_hi, Region.radius_lo, Region.radius_hi]
    have h : 2 * |c i| ≤ (n : ℤ) := by
      exact_mod_cast show (2:ℝ) * |(c i:ℝ)| ≤ n by linarith only [hc i, hp hn]
    have := le_abs_self (c i)
    have := neg_le_abs (c i)
    omega

namespace TurnAux

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def turn (g : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (-g) (-1) 1 0

lemma turn_det (g : Matrix ι ι ℝ) : (turn g).det ≠ 0 :=
  ((isUnit_iff_isUnit_det _).mp (IsUnit.of_mul_eq_one _
    (show turn g * fromBlocks 0 1 (-1) (-g) = 1 by
      simp [turn, fromBlocks_multiply]))).ne_zero

lemma triple {g : Matrix ι ι ℝ} (h : g.det ≠ 0) :
    turn g * turn g⁻¹ * turn g = fromBlocks g 0 0 g⁻¹ := by
  simp [turn, fromBlocks_multiply, mul_nonsing_inv _ h.isUnit, nonsing_inv_mul _ h.isUnit]

omit [Fintype ι] in
lemma continuous_turn : Continuous (turn (ι := ι)) := by unfold turn; fun_prop

def shelf : Set (Matrix ι ι ℝ) := {g | ∀ i j, g i j ∈ Metric.closedBall 0 1}

omit [Fintype ι] in
lemma compact : IsCompact (turn '' shelf (ι := ι)) := by
  have h : IsCompact (shelf (ι := ι)) :=
    isCompact_pi_infinite fun _ : ι => isCompact_pi_infinite fun _ : ι =>
      isCompact_closedBall (0 : ℝ) 1
  exact h.image continuous_turn

variable [Digit]

lemma scale (g : Matrix ι ι ℝ) (k : ℤ) :
    turn g =
      tickDiag (Sum.elim (fun _ => k) 0) *
      turn ((tick k)⁻¹ • g) *
      tickDiag (Sum.elim 0 (fun _ => -k)) := by
  rw [tickDiag_append, tickDiag_append, tickDiag_zero]
  have d (r : ℤ) : tickDiag (fun _ : ι => r) = tick r • 1 := by
    ext; simp [tickDiag, diagonal_apply, one_apply]
  rw [d, d]
  simp [turn, fromBlocks_multiply, ← smul_neg, tick_ne]

lemma offset (K : ℝ) :
    ∃ L : ℝ, ∀ S : ℝ, ∃ k : ℤ, Real.exp (K * max 1 S) ≤ tick k ∧
      |(k:ℝ)| ≤ L * max 1 S := by
  refine ⟨|K| / Real.log Digit.val + 1, fun S => ?_⟩
  let x := |K| * max 1 S
  have m : 0 ≤ Digit.index x := by
    rw [← Digit.index_zero]
    exact Digit.index_mono (by unfold x; positivity)
  refine ⟨Digit.index x + 1, ?_, ?_⟩
  · rw [tick_add, tick_one]
    exact (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))).trans
      (Digit.tick_index_next x).le
  · rw [Int.cast_add, Int.cast_one, abs_of_nonneg (by positivity),
      add_mul, one_mul, div_mul_eq_mul_div]
    exact add_le_add ((le_div_iff₀ Digit.log_base_pos).mpr (Digit.index_lower x)) (le_max_left ..)

variable [GLBase] [TickCloseFacts]

lemma flight (w : ℝ) (a : Bond) (K : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t (ι ⊕ ι)}, x.Close a S →
        ∀ g : Matrix ι ι ℝ, (∀ i j, ‖g i j‖ ≤ Real.exp (K * max 1 S)) →
          (x.act (turn g)).Close b S := by
  obtain ⟨L,hL⟩ := offset K
  obtain ⟨b,hb⟩ := TickCloseFacts.shift_close (ι := ι ⊕ ι) a L
  obtain ⟨d,hd⟩ := GLBase.compact w b
    (by rintro _ ⟨g,-,rfl⟩; exact turn_det g) (compact (ι := ι))
  obtain ⟨e,he⟩ := TickCloseFacts.shift_close (ι := ι ⊕ ι) d L
  refine ⟨e, ?_⟩
  intro A _ _ t hw S x hx g hg
  obtain ⟨k, big, little⟩ := hL S
  have z := (abs_nonneg _).trans little
  have hit : (tick k)⁻¹ • g ∈ shelf := by
    intro i j
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.smul_apply, norm_smul,
      norm_inv, Real.norm_of_nonneg (tick_pos k).le]
    simpa using (inv_mul_le_iff₀ (tick_pos k)).mpr
      (show ‖g i j‖ ≤ tick k * 1 by simpa using (hg i j).trans big)
  rw [scale g k, GLBase.act_mul _ (tickDiag_det _), GLBase.act_mul (tickDiag_det _) (turn_det _)]
  · refine he (hd hw (hb hx _ ?_) _ ⟨_,hit,rfl⟩) _ ?_
    all_goals rintro (_|_) <;> simp [little,z]
  · rw [det_mul]
    exact mul_ne_zero (tickDiag_det _) (turn_det _)

variable [GradeLaw] [TensorFacts]

lemma act_close (w : ℝ) (a : Bond) (K : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
        ∀ {g : Matrix ι ι ℝ}, Moderate (K * max 1 S) g → (x.act g).Close b S := by
  obtain ⟨b,hb⟩ := flight (ι := ι) w (a+a) K
  obtain ⟨c,hc⟩ := flight (ι := ι) w b K
  obtain ⟨d,hd⟩ := flight (ι := ι) w c K
  refine ⟨d, ?_⟩
  intro A _ _ t hw S x hx g hg
  suffices ((x.tensor x).act (fromBlocks g 0 0 g⁻¹)).Close d S by
    rw [GLBase.act_tensor hg.1 (by simp [hg.1])] at this
    simpa only [gradeQ_tensor] using close_gradeQ this
  rw [← triple hg.1, GLBase.act_mul _ (turn_det _), GLBase.act_mul (turn_det _) (turn_det _)]
  · exact hd hw (hc hw (hb hw (close_tensor hx hx) _ hg.2.1) _ hg.2.2) _ hg.2.1
  · rw [det_mul]
    exact mul_ne_zero (turn_det _) (turn_det _)

end TurnAux

theorem ModerateLaw.of_prerequisites [GLBase] [TickCloseFacts] [GradeLaw] [TensorFacts] : ModerateLaw where
  act_close := TurnAux.act_close

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
