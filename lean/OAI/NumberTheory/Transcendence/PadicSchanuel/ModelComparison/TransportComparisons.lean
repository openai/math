module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.MeasurementComparison
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.GeometricApproximation
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.ApproximateComparisons
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.PathTransport

/-!
# Transport of geometric comparison data

Use the arithmetic realizations of the geometric operators to transport the two
measurements, accounting for the changes of basis at the endpoints.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Pairing MetricComparison OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

open LocalWeights TorusPaths MatrixModels Matrix Calibration

section

variable [StateSpace.Facts] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
variable {s : MeasurementStage j}
variable {L : ℕ} {sh : Polylogarithm.Shape}

private abbrev winds (s : MeasurementStage j) (L : ℕ) (sh : Polylogarithm.Shape) :=
  ∀ i, GL sh.Wire (R L (s.band i))

variable (b : MeasurementData s) (w : WidthProfile)
variable (g : winds s L sh)

private abbrev relabel (x : Scene s sh.Wire) :=
  LimitState.relabel (fun i => fly (g i)) x

private lemma width_ok (s : MeasurementStage j) : CompatibleRadixScale s.batch.toScale s.band :=
  ⟨s.weight_tendsto,_,s.width_tendsto⟩

private lemma relabel_read [HasMatrixPermutationModels] [HasSubmoduleCharts] [Fact L.Prime]
    {P Q : ∀ i, Port L (s.band i) sh.Wire}
    (h : ∀ᶠ i in s.f.V, (P i).map (g i).val.mulVecLin = Q i)
    {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    relabel g ((reading s.batch P t).shift r) = (reading s.batch Q t).shift r := by
  rw [relabel, LimitState.relabel_shift ((width_ok s).qiso_fly g),
    (width_ok s).relabel_reading g P ht, (width_ok s).reading_congr ht h]

private abbrev move (y : b.Strip (s.words sh.Wire)) : b.Strip (s.words sh.Wire) :=
  fun i => run (MeasurementData.rename (s.wordsBase _) (s.wordsBase _) _ _ (fly (g i))) (y i)

private lemma coach_move (y : b.Strip (s.words sh.Wire)) (i) :
    coach b w _ (move b g y) i = run ((view s L sh).toEndomorphisms w i (g i)) (coach b w _ y i) :=
  (run_turn ..).symm

variable [Recenter.Laws]

private lemma reel_move [HasMatrixPermutationModels] [Fact L.Prime]
    {U : ℝ} {x} {y} (h : b.RecordsWithin (s.wordsBase sh.Wire) U x y) :
    b.RecordsWithin (s.wordsBase sh.Wire) U (relabel g x) (move b g y) :=
  h.relabel _ ((width_ok s).qiso_fly g)

variable (k : winds s L sh) (D : PairedOperator s.f ((view s L sh).productRack w))
variable (d : ∀ i, (view s L sh).endomorphisms w i) (y z : b.Strip (s.words sh.Wire)) {ε : ℝ}

omit [Recenter.Laws] in
private lemma forth
    (hD : ∀ i, D.arch i =
      (view s L sh).toEndomorphisms w i (k i) * d i * ((view s L sh).toEndomorphisms w i (g i))⁻¹)
    (h : ∀ᶠ i in s.f.V, dist (run (d i) (coach b w _ y i)) (coach b w _ z i) ≤ ε) :
    Close ε (play D (project b w.rack _ (move b g y)))
      (project b w.rack _ (move b k z)) := by
  refine h.mono fun i hi _ _ => ?_
  change dist (run (D.arch i) (coach b w _ (move b g y) i))
    (coach b w _ (move b k z) i) ≤ ε
  rwa [coach_move, coach_move, ← run_seq, ← mul_eq_seq, hD, inv_mul_cancel_right,
    mul_eq_seq, run_seq, dist_run]

private lemma back (he : 0 < ε)
    (hD : ∀ i, D.arch i =
      ((view s L sh).toEndomorphisms w i (k i))⁻¹ * d i * (view s L sh).toEndomorphisms w i (g i))
    {U : ℝ} {x} (hy : b.RecordsWithin (s.wordsBase sh.Wire) U x (move b g y))
    (hz : b.RecordsWithin (s.wordsBase sh.Wire) U x (move b k z))
    (still : ∀ t, b.RecordsWithin (s.wordsBase sh.Wire) U x t →
      ∀ᶠ i in s.f.V, dist (run (d i) (coach b w _ t i)) (coach b w _ t i) ≤ ε/2) :
    Close ε (play D (project b w.rack _ y)) (project b w.rack _ z) := by
  filter_upwards [still _ hy, (hy.close hz).eventually (ge_mem_nhds (half_pos he))]
    with i h hi
  intro _ _
  change dist (run (D.arch i) (coach b w _ y i)) (coach b w _ z i) ≤ ε
  rw [← dist_run ((view s L sh).toEndomorphisms w i (k i)), ← coach_move, ← run_seq, ← mul_eq_seq,
    hD, mul_assoc _ (d i), mul_inv_cancel_left, mul_eq_seq, run_seq, ← coach_move]
  refine (dist_triangle _ _ _).trans ((add_le_add h ?_).trans_eq (add_halves ε))
  rwa [coach, coach, dist_pack_left]

end

variable {p n L : ℕ} [Fact p.Prime]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel}

variable [StateSpace.Facts] [HasFullValueGroup]
variable {s : MeasurementStage (P.job d.d)} {u : LocalPriceExtension p}
variable (g : TwoStageEncoding B d) (l : SimultaneousMarking g.preset s u)
variable {E : ℕ}

@[expose] public def cam
    (large : E + 10 * d.R ≤ s.N)
    (tame : ∀ arc, (g.profile E l.sprite arc).ScaledTame s.K.tall s.S s.N) :
    MeasuredPair g s where
  sprite := l.sprite
  E := E
  large := large
  tame := tame
  χ := l.χ
  offset := l.offset
  offset_x := l.offset_x
  shift := l.shift
  short := l.short

private def book : KummerComparison.CyclotomicMarking s L where
  ζ m := (l.mark m).ζ
  primitive m := (l.mark m).ζ_prim
  χ := l.χ
  agree := by simpa only [Polylogarithm.spin, ← mul_div_assoc, mul_one, tatePeriod] using l.phase

private abbrev start : winds s L d.shape :=
  fun i => d.shape.scale (l.χ i)⁻¹

private lemma seed_start :
    relabel (start g l) (KummerComparison.geometricTateProfile s (d.shape.weight E) d.shape.grade) =
    KummerComparison.arithmeticTateProfile (book g l) (d.shape.weight E) d.shape.grade := by
  have : start g l = KummerComparison.markingChange (book g l) d.shape.grade := by
    funext i
    apply Units.ext
    rw [start, KummerComparison.markingChange, MovingFlags.beam_val]
    rfl
  rw [this]

variable [Fact L.Prime] [HasMatrixPermutationModels] [HasSubmoduleCharts]

omit [HasFullValueGroup] in
private lemma fixed_read {Q : ∀ i, Port L (s.band i) d.shape.Wire}
    (safe : ∀ᶠ i in s.f.V, d.Safe (Q i)) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    Fixed g ((reading s.batch Q t).shift r) := by
  intro h hh
  refine relabel_read h ?_ ht r
  filter_upwards [safe, hh] with i hi hg
  refine hi.invariant _ ?_ hg
  intro o j m hm hw
  by_contra hj
  exact (MvPolynomial.mem_support_iff.mp hm) (g.coeff_w (Bool.eq_false_iff.mpr hj) hw)

variable [Recenter.Laws] {b : MeasurementData s}
variable (large : E + 10 * d.R ≤ s.N)
variable (tame : ∀ arc, (g.profile E l.sprite arc).ScaledTame s.K.tall s.S s.N)

variable {w : WidthProfile} {y : TransportFamily (view s L d.shape) w} {α : (P.job d.d).P}
variable {U ε : ℝ} (he : 0 < ε)
variable (land : MonodromyApproximation b g E l.sprite y U (ε/2)) (pass : PathTransport l d y α)

private abbrev turnD (pass : PathTransport l d y α) :=
  pass.last * l.flip d (view s L d.shape) w α

include he land pass

private lemma turning (T : Probe s L d.shape.Wire)
    (h : T.matched ((cam g l large tame).peer α))
    (a) (ha : b.RecordsWithin (s.wordsBase _) U T.arcScene a)
    (r) (hr : b.RecordsWithin (s.wordsBase _) U T.baseScene r) :
    Close ε (play (turnD g l pass) (project b w.rack _ r)) (project b w.rack _ a) := by
  choose c hc using pass.last_arch
  let k : winds s L d.shape := fun i => (l.final d true i)⁻¹
  let j : winds s L d.shape :=
    fun i => d.shape.trans (Pi.single ThetaLimit.w (c i)) * k i * l.switch d α i
  let Q := fun i => (T.arc.pull i).map (k i).val.mulVecLin
  have safe : ∀ᶠ i in s.f.V, d.Safe (Q i) :=
    h.mono fun i hi => hi.1.twist_inv _ _

  refine back b w j k _ _ _ _ he ?_ ?_ ?_
    (land.still _ (fixed_read g safe T.temp_nonneg T.shift))
  · intro i
    dsimp only [j, k]
    rw [turnD, PairedOperator.arch_mul, hc, l.flip_arch, ← mul_eq_seq, map_mul, map_mul,
      map_inv, inv_inv]
    simp only [mul_assoc]
  · rw [← relabel_read j (P := T.base.pull) _ T.temp_nonneg]
    · exact reel_move _ _ hr
    filter_upwards [h, safe] with i hi si
    dsimp only [j]
    rw [Units.val_mul, mulVecLin_mul, Submodule.map_comp,
      show (T.base.pull i).map (l.switch d α i).val.mulVecLin = T.arc.pull i from hi.2,
      Units.val_mul, mulVecLin_mul, Submodule.map_comp]
    refine si.invariant_trans _ (funext fun x =>
      Pi.single_eq_of_ne (show d.shape.sel x ≠ .w by intro he; cases he) _)
  · rw [← relabel_read k (P := T.arc.pull) (.of_forall fun _ => rfl) T.temp_nonneg]
    exact reel_move _ _ ha

/-- The preview construction. -/
public lemma preview [KummerComparison.SplitTateInitialization] :
    Nonempty (ApproximateComparison b (l.charge α).permit ((cam g l large tame).peer α)
      ((cam g l large tame).scene true) ((cam g l large tame).scene false) U ε) := by
  have hw := fun i => (d.shape.weight_le E i).trans large
  have hd := d.shape.grade_le_weight E
  obtain ⟨t₀, ht⟩ := b.exists_records (s.wordsBase _) (KummerComparison.geometricTateProfile_band s hw hd)
  let x := project b w.rack _ (move b (start g l) t₀)
  have playbacks (arc : Bool) : ∃ u,
      b.Records (s.wordsBase _) ((cam g l large tame).scene arc) u ∧
      Close ε (play (pass.total arc) x) (project b w.rack _ u) := by
    obtain ⟨a, ha⟩ := b.exists_records (s.wordsBase _) (s.m.bandDial (tame arc))
    refine ⟨_, reel_move b (l.final d arc) ha, ?_⟩
    exact (forth b w _ _ _ _ _ _ (pass.arch arc) (land.carries arc _ ht _ ha)).weaken
      (half_le_self he.le)

  refine ⟨{
    M := w.rack
    sized := land.sized
    z := x
    admissiblePair := ?_
    A := pass.total true
    okA := pass.arc_ok
    arc := playbacks true
    C := pass.total false
    okC := pass.common_ok
    common := playbacks false
    D := turnD g l pass
    okD := (l.charge α).permit.arc.mul pass.last_ok (l.flip_ok ..)
    loc := pass.loc
    turn := turning g l large tame he land pass
  }⟩
  refine b.H.pack (b.H.cold land.sized) (KummerComparison.SplitTateInitialization.start b (book g l) hw hd ?_)
  rw [← seed_start]
  exact reel_move _ _ ht

end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
