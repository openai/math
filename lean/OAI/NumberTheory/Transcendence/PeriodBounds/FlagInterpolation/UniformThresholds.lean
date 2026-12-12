module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FullBandRules
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.StabilityAndMotion
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.StateInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Compatibility
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitDisplacement

/-!
# Uniform thresholds; assembly

Using GridOverlapLaws, can switch (for some computations) to a better
grid, which actually has the same nodes. So we retain the stated
thresholds. See also Exec.Bright and their use of a cross-gauge
comparison; here roles simpler, any one matching gauge for both grids suffices.

Also assembles Direct, via Vec.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

theorem Direct.of_prerequisites [StateSpace.WireLaw] : Direct where
  estimate hx _ _ hg _ close :=
    Vec.orbit_direct hx ((isUnit_iff_isUnit_det _).mp hg).ne_zero close

section
variable [Digit] [Arena.Facts] [OriginalSpaceLaws]
  {Ω I : Type} {Z : ThermalSequence Ω} {t : Therm} {N : ℕ} {W V : Square Z.B t}
open Station

private lemma isFace_change [Finite I]
    (e : ∀ i, Grid.In N i → W.node i = V.node i)
    (s : Side) {F : Tape (UltraGerm Z.B.U ℂ) I} (hf : Fits N F)
    {x} (h : (gridStation Z N W).IsFace s F x) : (gridStation Z N V).IsFace s F x := by
  obtain ⟨ft,de,d,A,a,b,c,hx⟩ := h
  refine ⟨ft,de,d,A,a,b,c,hx.trans ?_⟩
  have rim : (gridStation Z N W).rim s d = (gridStation Z N V).rim s d := by
    exact congrArg FullBand.cfamily (funext fun i => e _ (side_in _ (a.fits_iff.mp hf i) base_mem))
  rw [rim]

private lemma face_eq [Finite I]
    (e : ∀ i, Grid.In N i → W.node i = V.node i)
    (s : Side) {F : Tape (UltraGerm Z.B.U ℂ) I} (hf : Fits N F) :
    (gridStation Z N W).face s F = (gridStation Z N V).face s F := by
  have g : (gridStation Z N W).IsFace s F = (gridStation Z N V).IsFace s F :=
    funext fun _ => propext ⟨isFace_change e _ hf,
      isFace_change (fun i h => (e i h).symm) _ hf⟩
  have b : (gridStation Z N W).bottom I = (gridStation Z N V).bottom I :=
    congrArg FullBand.cfamily (funext fun _ => e _ base_in)
  unfold face
  rw [g,b]

variable [Fintype I] [DecidableEq I]

private lemma fog_lift
    (e : ∀ i, Grid.In N i → W.node i = V.node i)
    {r r'} (h : (gridStation Z N W).TiltedLaw I r)
    (h' : (gridStation Z N V).TiltedLaw I r') : (gridStation Z N W).TiltedLaw I r' where
  whole s _ _ hf hg ξ w := by
    rw [face_eq e _ hf, face_eq e _ hg]
    exact h'.whole s hf hg ξ w
  dormant s _ _ hf hg _ a w := h.dormant s hf hg a fun p => by
    obtain ⟨E,b,c⟩ := w p
    exact ⟨E,fun i j => (haze_ne_iff (by decide)).mpr (b i j).mist,c⟩

end

open Station

-- Compare HodgeBounds.RankEstimate, Finale.
private lemma z_spry [Digit] [OriginalSpaceLaws] {Ω : Type} (Z : ThermalSequence Ω) (i) :
    (Z.B.arena i).Spry := inferInstanceAs (Z.fuel i).A.Spry

theorem HodgeGridLaws.of_prerequisites [Grid.Hodge] [Grid.GridOverlapLaws] (blink : DisplacementContinuity)
    [OrientationPerturbation] : HodgeGridLaws where
  spry Z i := z_spry Z i
  -- Compare LocalEstimates.Exec.Fueled
  paint Z N hn t hw hl hu := by
    obtain ⟨a,b⟩ := Grid.Hodge.activation Z
    obtain ⟨W,w,-,-,mark⟩ := Grid.Hodge.produce Z Grid.Hodge.matching t hw hl hu N hn
    exact ⟨W,⟨a,b,mark a b⟩,_,w.toCore⟩
  pass h x y hxy := by
    -- As OAI.NumberTheory.Transcendence.Schanuel.Specialization.Simultaneous etc.
    rename_i E
    have c := Set.countable_iUnion h
    have hc : ¬ Set.Ioo x y ⊆ ⋃ i, E i := fun sub =>
      hxy.not_ge (Cardinal.Real.Ioo_countable_iff.mp (c.mono sub))
    obtain ⟨b,bb,good⟩ := Set.not_subset.mp hc
    exact ⟨c,b,bb,fun i hi => good (Set.mem_iUnion_of_mem i hi)⟩
  equip Z a ha P hP t hl hu N σ W g m := by
    obtain ⟨built,step,-⟩ := Grid.Hodge.sharpen Z ha hP g m
    have p : (gridStation Z N W).Pitched P σ := ⟨⟨g,Z.trace⟩,built⟩
    refine ⟨p, step, ?_⟩
    intro I _ _
    obtain ⟨V,d,-,-,mark⟩ := Grid.Hodge.produce Z hP t g.width hl hu N g.size
    have pin := m.marker_eq.trans (mark a ha).marker_eq.symm
    have := z_spry Z
    have e (i) (h : Grid.In N i) : W.node i = V.node i :=
      Grid.GridOverlapLaws.agrees Z.trace hP g d.toCore pin h h
    have q : (gridStation Z N V).Pitched P (Grid.speed N) := ⟨⟨d.toCore,Z.trace⟩,d.toBuilt⟩
    refine ⟨fog_lift e (OrientationPerturbation.fog p _) (OrientationPerturbation.fog q _), ?_⟩
    intro X T D r s lt f g' h' E
    let Y : (gridStation Z N V).AdaptedOrientations I := ⟨X.frame,X.deg,X.clear,X.range⟩
    have base : lineup W (X.deg .plus) (X.deg .minus) = lineup V (Y.deg .plus) (Y.deg .minus) :=
      congrArg FullBand.cfamily (funext fun i => e _ ⟨X.range _ i,X.range _ i⟩)
    have val : X.total = Y.total := congrArg (FullBand.wire X.frame) base
    rw [val]
    obtain ⟨_,law⟩ := blink
    exact (law q Y T D r s lt f g' h' E).2.2.2

theorem GlobalAssignmentBounds.of_prerequisites [HodgeGridLaws] [GridAssignmentBounds] [LocalAssignmentBounds] [ThermalInput] [StateSpace.DialLaw] :
    GlobalAssignmentBounds where
  lanterns Z _ ha _ hP _ hl hu _ N _ g m := by
    obtain ⟨p,step,c⟩ := HodgeGridLaws.equip Z ha hP hl hu g m
    have exists_approximate_delta := LocalAssignmentBounds.lanterns _ p step
    refine { exists_approximate_delta with lights := ?_ }
    intro ξ q
    exact { exists_approximate_delta.lights q with toMobile := p.mobile_of q (fun _ _ _ => (c _).fog) }

private lemma duty_award [GlobalAssignmentBounds] [Digit] {Ω : Type} (Z : ThermalSequence Ω)
    {a : Activation Z.B} (ha : a.ActivatedSeed Z.K)
    {P : PairGauge} (hP : Vec.Matches P) {t : Therm} (hl : 0 < t.l) (hu : t.u < 1)
    {N : ℕ} {σ} {W : Square Z.B t} (g : Grid.Core P Z.K N σ W) (mark : a.Mark W) :
    BoundedAssignments Z N W :=
  let exists_approximate_delta := GlobalAssignmentBounds.lanterns Z ha hP hl hu g mark
  ⟨exists_approximate_delta,fun q _ => (exists_approximate_delta.lights q).floor Z ha g.width mark⟩

theorem GridThresholds.of_prerequisites [HodgeGridLaws] [GlobalAssignmentBounds] : GridThresholds where
  award Z _ ha _ hP _ hl hu _ _ _ g m := duty_award Z ha hP hl hu g m
  grant Z _ hl hu _ _ p :=
    let ⟨⟨_,ha,m⟩,_,g⟩ := p
    duty_award Z ha Grid.Hodge.matching hl hu g m

theorem FlagMotionLaws.of_prerequisites [GridThresholds] [TransverseCharts.Bill] : FlagMotionLaws where
  slides Z _ ha _ hP _ hl hu _ _ _ g m _ q :=
    letI := HodgeGridLaws.spry Z
    TransverseCharts.Bill.slides (HodgeGridLaws.equip Z ha hP hl hu g m).1 hP q
  sample Z N hn t hw hl hu := by
    obtain ⟨W,p⟩ := HodgeGridLaws.paint Z N hn t hw hl hu
    have d := GridThresholds.grant Z hl hu p
    obtain ⟨b,hb,e⟩ := (HodgeGridLaws.pass (fun _ : Unit => d.countable) zero_lt_one).2
    let ξ := Splits.single b hb.1 hb.2
    have q : Generic Z.K N W ξ := ⟨e (),e ()⟩
    refine ⟨W,ξ,_,d.lights q,?_,(etaFloor_pos b).trans_le (d.stipend q le_rfl hb.2)⟩
    obtain ⟨⟨_,ha,m⟩,_,g⟩ := p
    let := HodgeGridLaws.spry Z
    intro _ _ _ _ _ _ _ _ _ _ _ hw
    exact TransverseCharts.Bill.slides (HodgeGridLaws.equip Z ha Grid.Hodge.matching hl hu g m).1
      Grid.Hodge.matching q hw

/-! ## Also assemble FullBandDefects -/

open FullBand

theorem FullBandDefects.of_prerequisites [Stove] [StateSpace.DialLaw] [StateSpace.MaxwellDialLaw] :
    FullBandDefects where
  defect x mx l z nz := by
    rw [mx.wire_scalar nz]
    refine ⟨?_,rfl,fun e => by rw [e,Real.log_one,neg_zero,StateSpace.dial_zero]⟩
    have h := StateSpace.RMaxwell.D_dial mx.real l (- Real.log ‖z‖) 0
    rw [StateSpace.dial_zero] at h
    have pos := norm_pos_iff.mpr nz
    have aux (y : ℝ) (hy : 0 ≤ y) : √y * ‖z‖ = √(y * ‖z‖ ^ 2) := by
      rw [Real.sqrt_mul hy _, Real.sqrt_sq pos.le]
    rw [h, two_mul, Real.exp_add, ← pow_two, mul_zero, Real.exp_zero, Real.exp_neg, Real.exp_log pos,
      div_inv_eq_mul, aux _ (by positivity),
      add_mul, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow, one_mul,
      Real.log_sqrt (by positivity)]
    ring
  rules _ _ _ _ := {
    scalar _ mx := mx.wire_scalar_le
    triangular x y := wire_blockLower_scalar_iff x y
    order h := ⟨length_mono h, eq_of_length_le h⟩
    via x y := ⟨D_via_sup x y, D_via_inf x y⟩
    lattice mx my := ⟨mx.inf my, mx.sup my⟩
    action _ u _ mx := mx.wire u
    reflection x y := ⟨conj_conj x, conj_inf x y, conj_sup x y, Maxwell.conj⟩
    mirror _ u x := conj_wire u x
    tensors x x' y y' := ⟨length_ctensor x y, D_ctensor x x' y y',
      (ctensor_inf x x' y y').symm, (ctensor_sup x x' y y').symm, Maxwell.ctensor⟩
    stack _ := Maxwell.cfamily
    reflect_stack := conj_cfamily
    conj_dial := conj_dial
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
