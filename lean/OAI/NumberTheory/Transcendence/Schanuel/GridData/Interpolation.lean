module

public import OAI.NumberTheory.Transcendence.Schanuel.GridData.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Sequence
public import OAI.NumberTheory.Transcendence.Schanuel.Signs.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.WeightCut.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Horizontal
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Uniformity
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed
public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Lifting
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Realization
public import OAI.NumberTheory.Transcendence.Schanuel.Cylinder.UniformRule
public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Activation
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.NormalPairs
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Step

/-!
# Constructing an active filtration

The scalar witnesses and elliptic calibration use the same transmission.
Disk interpolation along the cylinder gives the activity estimate at each step.
-/

public section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.GridData

open Filter Topology Growth MovingFlags
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

/-! ## Pointwise resources -/

theorem resources [MatrixAction.Realization] (lights : EllipticReturn.UniformCalibration) (fuse : Cylinder.UniformRule.ExistsRule)
    (pieces : ∀ i, Nonempty (GridData (M.arena i) (M.k i))) :
    Nonempty (ScalarTest M) ∧
    (∃ tail : ∀ i, (M.arena i).Buffered, @Lit _ M tail) ∧
    Cylinder.Sturdy M.toScaledFamily M.k := by
  obtain ⟨R, lantern⟩ := lights
  obtain ⟨p, rule, cylinder⟩ := fuse
  have point {A : StateSpace} {k : ℝ} (h : Nonempty (GridData A k)) :
      ∃ _ : MatrixAction A k ThermalSystem.peak,
      ∃ tail : A.Buffered, @EllipticReturn.HasCalibration R A k tail ∧ p A k := by
    obtain ⟨⟨_, _, temp, E, kit, _, rfl, _, T⟩⟩ := h
    -- Supply MatrixAction using kit gauge, flame etc.
    obtain ⟨theater⟩ :=
      MatrixAction.Realization.actionFamily temp E.flame E.unitCtrl E.dialLaw inferInstance T
    -- Equip this transmission with compatible tail structures.
    let := T.bufferedB
    let := T.bufferedA
    let := T.buffered_tr
    -- Use kit palette; both rules, on the same arenas.
    exact ⟨theater, T.bufferedA, lantern T E.pal E.tailed, cylinder T E.pal E.tailed⟩
  choose play tail lit rule_ok using fun i => point (pieces i)
  exact ⟨⟨⟨ThermalSystem.peak, play⟩⟩, ⟨tail, R, .of_forall lit⟩, p, rule, rule_ok⟩

/-! ## The high band -/

/-- Bit count to add to N when restricting to the high half. -/
private theorem width_choice (M : DigitScale ι) :
    ∃ L : ι → ℕ, L ≤ M.N ∧ M.eval (fun i => (L i : ℝ)) ≤ 3 ∧
      ∀ᶠ i in M.U, M.k i ≤ 2 ^ L i := by
  refine ⟨fun i => min (WeightCut.mid M 1 i) (M.N i), fun i => min_le_right .., ?_, ?_⟩
  · calc
      _ ≤ M.eval (fun i => (WeightCut.mid M 1 i * Real.log 2) * 3) := by
        refine M.eval_mono (.of_forall fun i => ?_)
        rw [mul_assoc]
        exact (Nat.cast_le.mpr (min_le_left ..)).trans
          (le_mul_of_one_le_right (by positivity) (by
            linarith [Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)]))
      _ = 3 := by rw [Scale.eval_mul_const, WeightCut.eval_mid, Nat.cast_one, one_mul, map_ofNat]
  · filter_upwards [WeightCut.outer_le M 1, M.K.grows.eventually (WeightCut.power_lower 1)]
      with i hi hk
    have h : WeightCut.mid M 1 i ≤ M.N i := le_trans (Nat.le_add_right ..) hi
    rw [min_eq_left h, WeightCut.mid, WeightCut.radius, mul_one]
    rw [one_mul] at hk
    exact hk

/-! ## Building the ladder -/

variable [StateSpace.Facts] [Microstates.Ready]

theorem ladder [ScalarTest.Bounds] [ScalarTest.Lift] [BackwardExtension.SequenceExistence]
    (quad : EllipticReturn.SeedReturn) (W : ScalarTest M)
    [∀ i, (M.arena i).Buffered] (lit : Lit M)
    (hN : Tendsto (fun i => (M.N i : ℝ) / (M.k i * √(M.r i))) M.U (𝓝 0)) :
    Nonempty (BackwardExtension.DescendingSequence (W.fullTest true)) := by
  obtain ⟨L, small, short, deep⟩ := width_choice M
  have seed : BackwardExtension.Seed L (W.fullTest false) (W.fullTest true) := {
    le_N := small
    short := short
    fits := quad M hN small deep W
    low := W.low_fullTest small deep
    meet := W.fullTest_inf
    flip := W.fullTest_conj true
    tightA := W.fullTest_tight false
    tightB := W.fullTest_tight true
    maxwellA := W.fullTest_maxwell false
    maxwellB := W.fullTest_maxwell true
    liftableA := W.fullTest_liftable false
    liftableB := W.fullTest_liftable true
    pos := W.fullTest_pos
    cost := W.fullTest_length true
  }
  exact BackwardExtension.SequenceExistence.exists_sequence M lit seed

/-! ## Interpolation -/

theorem interpolate (cube : Cylinder.VeroneseInterpolation) (machinery : Interpolation.HorizontalExtension)
    (rule : Cylinder.Sturdy M.toScaledFamily M.k)
    {a : FullRegister M Unit} (stairs : BackwardExtension.DescendingSequence a)
    {I : Type} [Fintype I] [DecidableEq I] (b : HorizontalDisc M.U I) :
    Disc (fun z =>
      Register.push (b.see z).val (Register.lineup fun i => stairs.p (b.degree i))) := by
  let d := Finset.univ.sup b.degree
  let x : Fin (d+1) → FullRegister M Unit := fun i => stairs.p i.val
  have anti : Antitone x := fun _ _ h => stairs.anti h
  have tight : ∀ i, FullRegister.Tight (x i) := fun _ => stairs.tight _
  have maxwell : ∀ i, Register.Maxwell M (x i) := fun _ => stairs.maxwell _
  -- Positive steps → string interpolation
  have string : Interpolation.VeroneseDisk x := cube x rule anti stairs.zero.le tight maxwell
    (fun i => stairs.pos i.val)
    (by
      rw [← stairs.zero]
      exact (stairs.resolved d).sub inf_le_left (stairs.anti (Nat.zero_le d)) le_rfl)
  -- String → horizontal interpolation
  have flow : Interpolation.Flow x := machinery x (Nat.succ_ne_zero _) anti tight maxwell
    (fun _ => stairs.liftable _)
    (fun i j => (stairs.normal i).symm.trans (stairs.normal j)) string
  simp_rw [HorizontalDisc.see, linearGerm_val]
  exact flow (g := fun i z => (b.spin i z).val) (fun i => ⟨b.degree i, Nat.lt_succ_of_le
    (Finset.le_sup (f := b.degree) (Finset.mem_univ i))⟩) b.tiny

/-! ## The signal -/

theorem reserve [ScalarTest.Bounds] (W : ScalarTest M) (stairs : BackwardExtension.DescendingSequence (W.fullTest true))
    {β : ℝ} (lo : 0 < β) (hi : β < 1) (j : ℕ) :
    algebraMap ℝ _ ((1 - β) / 3) ≤
      Signs.active (stairs.p (j+1)) (stairs.p j) ((M.K.pow β lo).shade 1) := by
  rw [stairs.active_eq j (LogScale.shade_sub (IntermediateScale.pow M.K lo hi) one_pos), LogScale.shade]
  refine W.fullTest_edge true lo hi (.of_forall fun i => ?_)
  rw [neg_one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact ⟨le_rfl, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (M.k_pos i).le β))⟩

omit [StateSpace.Facts] in
theorem FiltrationExists.of_estimates
    [DigitScale.Facts]
    [MatrixAction.Realization] [ScalarTest.Bounds] [ScalarTest.Lift]
    (lights : EllipticReturn.UniformCalibration) (quad : EllipticReturn.SeedReturn) [BackwardExtension.SequenceExistence]
    (fuse : Cylinder.UniformRule.ExistsRule) (cube : Cylinder.VeroneseInterpolation) (machinery : Interpolation.HorizontalExtension) :
    FiltrationExists := by
  intro _ ι M hN pieces
  obtain ⟨⟨W⟩, ⟨_, lit⟩, rule⟩ := resources lights fuse pieces
  obtain ⟨stairs⟩ := ladder quad W lit hN
  intro β _ hi
  exact ⟨{
    p := stairs.p
    zero := stairs.zero
    anti := stairs.anti
    band j := (stairs.tight j).band
    cost := stairs.cost
    maxwell := stairs.maxwell
    tight := stairs.tight
    transverse := stairs.transverse
    resolved := stairs.resolved
    active lo j := reserve W stairs lo hi j
    disc b := interpolate cube machinery rule stairs b
  }⟩

end OAI.NumberTheory.Transcendence.Schanuel.GridData
