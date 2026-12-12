module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.GeometricApproximation
public import OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction.ScaledFlags

/-!
# Composition of flag transports along paths

Compose the local transports with the two identifications at each change of code. The
intermediate endpoint gives the common-path estimate and the final endpoint gives the arc
estimate.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction

open OAI.NumberTheory.Transcendence.Schanuel OAI.Analysis Circuit MovingFlags OAI.NumberTheory.Transcendence.Schanuel.Growth
open Filter Matrix Polylogarithm MatrixModels TorusPaths ModelComparison
open scoped Alphabet Topology

variable [StateSpace.Facts]

section

variable {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}

abbrev panel (s : MeasurementStage j) (sh : Shape) (w : WidthProfile) :=
  w.rack.prod (s.words sh.Wire)

abbrev LegDoor (s : MeasurementStage j) (sh : Shape) (w : WidthProfile) (i : s.f.I) :=
  let X := (panel s sh w).post j.plan (s.f.n i)
  X ⇝ X

abbrev Track (s : MeasurementStage j) (sh : Shape) (w : WidthProfile) :=
  ∀ i, LegDoor s sh w i

abbrev Roll (s : MeasurementStage j) (sh : Shape) :=
  Register s.batch s.band sh.Wire

variable {s : MeasurementStage j} {sh : Shape} [Recenter.Laws]

/-- Travel between macro objects: unit caps, all tapes. -/
structure Carries (b : MeasurementData s) (w : WidthProfile) (x y : Roll s sh)
    (t : Track s sh w) (cost : ℝ) : Prop where
  band : y.Band 0 1
  dist_le :
    ∀ a, b.Records (s.wordsBase _) x a →
    ∀ c, b.Records (s.wordsBase _) y c →
      ∀ᶠ i in s.f.V, dist (run (t i) (coach b w _ a i)) (coach b w _ c i) ≤ cost

namespace Carries

variable {b : MeasurementData s} {w : WidthProfile} {x y z : Roll s sh} {ε δ : ℝ}
  {t t' : Track s sh w}

lemma mono (h : Carries b w x y t ε) (le : ε ≤ δ) : Carries b w x y t δ :=
  ⟨h.band, fun _ a _ c => (h.dist_le _ a _ c).mono fun _ hi => hi.trans le⟩

lemma trans (h : Carries b w x y t ε) (k : Carries b w y z t' δ) :
    Carries b w x z (fun i => t' i * t i) (ε + δ) := by
  obtain ⟨m, hm⟩ := b.exists_records (s.wordsBase sh.Wire) h.band
  refine ⟨k.band, fun a ha c hc => ?_⟩
  filter_upwards [h.dist_le _ ha _ hm, k.dist_le _ hm _ hc] with i h k
  rw [mul_eq_seq, run_seq]
  exact (dist_triangle ..).trans (add_le_add (by rw [dist_run]; exact h) k)

lemma one (hx : x.Band 0 1) (pos : 0 < ε) : Carries b w x x (fun _ => 1) ε := by
  refine ⟨hx, fun a ha c hc => ?_⟩
  filter_upwards [(ha.close hc).eventually (ge_mem_nhds pos)] with i hi
  rw [one_eq_idG, run_id, coach, coach]
  exact (dist_pack_left ..).trans_le hi

end Carries

def Hop.Static (h : Hop s sh) (L : ℕ) [Fact L.Prime] (x : Roll s sh) : Prop :=
  ∀ u : ∀ i, GL sh.Wire (MatrixModels.R L (s.band i)),
    (∀ᶠ i in s.f.V, u i ∈ sh.returns (h.code i) h.dir _) →
    LimitState.relabel (fun i => fly (u i)) x = x

structure Ticket (b : MeasurementData s) (g : Gauge s sh) (h : Hop s sh)
    (L : ℕ) [Fact L.Prime] (w : WidthProfile) (U cost : ℝ) (t : Track s sh w) : Prop where
  travel : Carries b w (h.picture g false) (h.picture g true) t cost
  still : ∀ x, h.Static L x → ∀ r, b.RecordsWithin (s.wordsBase _) U x r →
    ∀ᶠ i in s.f.V, dist (run (t i) (coach b w _ r i)) (coach b w _ r i) ≤ cost

end

open Calibration

variable {p n L : ℕ} [Fact p.Prime]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel}

def Cap (G : TwoStageEncoding B d) (C : ℕ) : Prop :=
  ∀ᶠ m in D.U, ∀ full, d.shape.CodeBounds (G.code m full) (D.clock.k m ^ C)

/-- A journey on this stage. -/
structure Run (G : TwoStageEncoding B d) (s : MeasurementStage (P.job d.d)) where
  g : Gauge s d.shape
  C : ℕ
  cap : Cap G C
  sea : g.Seaworthy C
  F : Sprite G.preset s
  logs : Bool → s.f.I → ℕ → ThetaLimit n → ℂ
  drift : ∀ᶠ i in s.f.V, ∀ arc, Tendsto (logs arc i) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud
    (𝓝 ((F.torusCenters i).ℓ arc false false))

namespace Run

variable {G : TwoStageEncoding B d} {s : MeasurementStage (P.job d.d)} (r : Run G s)
variable (arc : Bool) (e : PathStep (ThetaLimit n))

abbrev point (b : Bool) : Finset (ThetaLimit n) :=
  if b then e.dst .v .w else e.src .v

def hop : Hop s d.shape where
  code i := e.selectExceptional (G.code (s.f.n i) false) (G.code (s.f.n i) true)
  dir := e.dir .v .w
  nominal b i := mask (point e b) ((r.F.torusCenters i).ℓ arc false false)
  actual b i n := mask (point e b) (r.logs arc i n)

omit [StateSpace.Facts] in
private lemma side (x : ThetaLimit n → ℂ) (a b : Bool) :
    EqOutside (e.dir .v .w) (mask (point e a) x) (mask (point e b) x) := by
  intro q h
  cases a <;> cases b
  · rfl
  · exact e.mask_eq .v .w x h
  · exact (e.mask_eq .v .w x h).symm
  · rfl

private lemma nom_v (b i) :
    (r.hop arc .v).nominal b i = (r.F.torusCenters i).ℓ arc b false := by
  funext q
  change mask (point PathStep.v b) _ q = _
  cases b
  · simp [point, mask, PathStep.src]
  · simp only [point, ↓reduceIte, PathStep.dst, mask, Finset.mem_erase, Finset.mem_univ, and_true]
    cases q <;> first | rfl | simp [TorusCenters.ℓ, TorusCenters.q]

private lemma nom_w (b i) :
    (r.hop arc .w).nominal b i = (r.F.torusCenters i).ℓ arc true b := by
  funext q
  change mask (point PathStep.w b) _ q = _
  cases b <;> simp only [point, Bool.false_eq_true, ↓reduceIte, PathStep.src, PathStep.dst, mask,
    Finset.mem_erase, Finset.mem_univ, and_true]
  all_goals cases q <;> first | rfl | simp [TorusCenters.ℓ, TorusCenters.q]

private lemma weather (s : MeasurementStage (P.job d.d)) :
    ∀ᶠ i in s.f.V, s.clock.k i ^ 2 ≤ height s i / 100 ∧
      2 * Real.log 2 ≤ s.clock.k i ^ s.s := by
  filter_upwards [s.clock.grows.eventually (eventually_ge_atTop 100),
    s.S.grows.eventually (eventually_ge_atTop (2*Real.log 2))] with i hi hi'
  refine ⟨(le_div_iff₀ (by norm_num : (0:ℝ) < 100)).mpr ?_, hi'⟩
  unfold height
  refine le_trans ?_ (pow_le_pow_right₀ (s.clock.one_lt_k i).le (by decide : 3 ≤ 5))
  rw [pow_succ _ 2]
  exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)

private lemma port (full : Bool) (le : full ≤ arc) (v w : Bool) :
    ∀ᶠ i in s.f.V, d.shape.AdmissibleEndpoint (G.code (s.f.n i) full) (height s i)
      ((r.F.torusCenters i).ℓ arc v w) := by
  filter_upwards [weather s, r.F.exists_regularSplit] with i hi hb
  refine ⟨fun q => (hb.small arc v w q).trans hi.1, fun m hm => ?_⟩
  have fits : Calibration.Fits arc (s.clock.k i) s.clock.a m := by
    rcases eq_or_ne full arc with rfl | ne
    · exact G.fits hm
    have pair : full = false ∧ arc = true := by
      revert le ne
      cases full <;> cases arc <;> decide
    obtain ⟨rfl, rfl⟩ := pair
    exact Calibration.Fits.arc (G.fits hm) (s.clock.one_lt_k i).le
      (s.clock.a_lt.le.trans (by norm_num))
  have spin_eq : spin ∘ (r.F.torusCenters i).ℓ arc v w = (r.F.torusCenters i).q arc v w :=
    funext (hb.exp arc v w)
  rw [spin_dot, spin_eq]
  refine (hb.decay arc v w m fits).trans ?_
  have hm' : (1 : ℝ) ≤ m .u := by exact_mod_cast G.pos hm
  have half : 1 / (2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  rw [half, Real.exp_le_exp, neg_le_neg_iff]
  exact (le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hm').trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀' (by norm_num)).mpr hi.2)
      (zero_le_one.trans hm'))

lemma rated (he : e.Allowed arc) : (r.hop arc e).Rated r.C := by
  refine ⟨?_, fun b => ?_, fun b => ?_,
    fun _ => side e _, fun _ _ => side e _⟩
  · filter_upwards [s.f.tendsto.eventually r.cap] with i hi
    have hk : s.clock.k i ≤ height s i :=
      le_self_pow₀ (s.clock.one_lt_k i).le (by decide)
    have hh : 0 ≤ height s i ^ r.C := pow_nonneg ((s.clock.k_pos i).le.trans hk) _
    have C := pow_le_pow_left₀ (s.clock.k_pos i).le hk r.C
    cases e
    · change d.shape.CodeBounds 0 _
      constructor
      · simpa using hh
      · simp
      · simp [hh]
    · exact (hi false).mono C
    · exact (hi true).mono C
  · cases e with
    | log q m =>
      filter_upwards [weather s, r.F.exists_regularSplit] with i hi hb
      change d.shape.AdmissibleEndpoint 0 _ (mask _ _)
      refine ⟨fun q => ?_, by simp⟩
      rw [mask]
      split
      · exact (hb.small ..).trans hi.1
      · rw [norm_zero]
        exact (sq_nonneg _).trans hi.1
    | v =>
      simp_rw [nom_v]
      exact r.port _ false (by simp) _ _
    | w =>
      simp_rw [nom_w]
      exact r.port _ true (he rfl).ge _ _
  · have cont : Continuous (mask (point e b) : (ThetaLimit n → ℂ) → ThetaLimit n → ℂ) := by
      refine continuous_pi fun q => ?_
      unfold mask
      split
      · exact continuous_apply _
      · exact continuous_const
    filter_upwards [r.drift] with i hi
    exact cont.continuousAt.tendsto.comp (hi arc)

omit [StateSpace.Facts] in
private lemma log_avail (q : ThetaLimit n) (m : Finset (ThetaLimit n)) :
    (PathStep.log q m).Allowed arc := by intro h; cases h
omit [StateSpace.Facts] in
private lemma v_avail : (PathStep.v : PathStep (ThetaLimit n)).Allowed arc := by intro h; cases h
omit [StateSpace.Facts] in
private lemma w_avail : (PathStep.w : PathStep (ThetaLimit n)).Allowed true := fun _ => rfl

abbrev pre (m : Finset (ThetaLimit n)) (i : s.f.I) :=
  d.shape.flag 0 (mask m ((r.F.torusCenters i).ℓ arc false false))

abbrev shade (m : Finset (ThetaLimit n)) :=
  r.g.read (r.pre arc m)

private lemma pre_fit (m) : r.g.Fitted (r.pre arc m) :=
  (r.rated arc (.log .v m) (log_avail _ _ _)).fitted r.sea false

abbrev zeroRoll :=
  KummerComparison.geometricTateProfile s r.g.wt d.shape.grade

private lemma origin : r.shade arc ∅ = r.zeroRoll := by
  have e : r.pre arc ∅ = 1 := by
    funext i
    change d.shape.flag 0 _ = 1
    rw [Shape.flag_zero]
    have em : mask ∅ ((r.F.torusCenters i).ℓ arc false false) = 0 := funext fun _ => by simp [mask]
    rw [em]
    simp
  unfold shade Gauge.read Gauge.profile Shape.series
  rw [e, map_one]

private lemma junction :
    ∀ᶠ i in s.f.V, TransitionBounds d (G.code (s.f.n i)) (s.clock.k i ^ (1 + D.a / 16))
      (r.F.torusCenters i) := by
  filter_upwards [s.f.tendsto.eventually G.junction, r.F.exists_regularSplit] with i hj hb using
    hj s.s s.s_mem _ _ _ hb

private lemma to_first : r.shade arc Finset.univ = (r.hop arc .v).picture r.g false := by
  refine r.g.same (b := 1 + D.a / 16) (by linarith only [D.a_pos]) (r.pre_fit arc _)
    ((r.rated arc _ (v_avail _)).fitted r.sea false) ?_
  filter_upwards [r.junction] with i hi
  have eq : mask Finset.univ ((r.F.torusCenters i).ℓ arc false false) = _ :=
    show _ = (r.F.torusCenters i).ℓ arc false false from funext fun q => by simp [mask]
  rw [pre, eq, Hop.frame, nom_v]
  exact hi.first arc

private lemma to_last :
    (r.hop true .v).picture r.g true = (r.hop true .w).picture r.g false := by
  refine r.g.same (b := 1 + D.a / 16) (by linarith only [D.a_pos])
    ((r.rated _ _ (v_avail _)).fitted r.sea true)
    ((r.rated _ _ w_avail).fitted r.sea false) ?_
  filter_upwards [r.junction] with i hi
  rw [Hop.frame, nom_v, Hop.frame, nom_w]
  exact hi.second

private lemma end_common :
    G.nominal r.F false = (r.hop false .v).frame true := by
  funext i
  rw [Hop.frame, nom_v]
  rfl

private lemma end_arc :
    G.nominal r.F true = (r.hop true .w).frame true := by
  funext i
  rw [Hop.frame, nom_w]
  rfl

lemma tame : (G.profile r.g.E r.F arc).ScaledTame s.K.tall s.S s.N := by
  change (r.g.profile (G.nominal r.F arc)).ScaledTame _ _ _
  apply r.g.tame
  cases arc
  · rw [r.end_common]
    exact (r.rated _ _ (v_avail _)).fitted r.sea _
  · rw [r.end_arc]
    exact (r.rated _ _ w_avail).fitted r.sea _

variable [Fact L.Prime] [Recenter.Laws]

structure Paid (b : MeasurementData s) (w : WidthProfile) (U δ : ℝ)
    (y : TransportFamily (view s L d.shape) w) : Prop where
  pos : 0 < δ
  ticket (arc : Bool) (e : PathStep (ThetaLimit n)) : e.Allowed arc →
    Ticket b r.g (r.hop arc e) L w U δ (fun i => y.leg arc i e)

variable {b : MeasurementData s} {w : WidthProfile} {U δ : ℝ} {y : TransportFamily (view s L d.shape) w} {r}

private lemma Paid.log (h : r.Paid b w U δ y) (l : List (ThetaLimit n)) :
    Carries b w r.zeroRoll (r.shade arc l.toFinset)
      (fun i => coordinateProduct (y.leg arc i) l) (((l.length : ℝ) + 1) * δ) := by
  induction l with
  | nil =>
    rw [← r.origin arc, List.toFinset_nil]
    exact Carries.one (r.g.band (r.pre_fit _ _)) (by simpa using h.pos)
  | cons q l ih =>
    rw [List.toFinset_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact ih.trans (h.ticket arc _ (log_avail _ q l.toFinset)).travel

private lemma Paid.via (h : r.Paid b w U δ y) :
    Carries b w r.zeroRoll ((r.hop arc .v).picture r.g true)
      (y.prefixTransport arc) ((((Fintype.card (ThetaLimit n)) : ℝ) + 1) * δ + δ) := by
  have ih := h.log arc Finset.univ.toList
  rw [Finset.toList_toFinset, Finset.length_toList, Finset.card_univ, r.to_first] at ih
  exact ih.trans (h.ticket arc _ (v_avail _)).travel

private lemma Paid.total (h : r.Paid b w U δ y) :
    Carries b w r.zeroRoll (r.g.read (G.nominal r.F arc))
      (y.total arc) (((Fintype.card (ThetaLimit n) : ℝ) + 3) * δ) := by
  cases arc with
  | false =>
    rw [r.end_common]
    exact (h.via false).mono (by linarith only [h.pos])
  | true =>
    rw [r.end_arc]
    have ih := h.via true
    rw [r.to_last] at ih
    exact (ih.trans (h.ticket true _ w_avail).travel).mono (le_of_eq (by ring))

lemma Paid.landing {ε : ℝ} (h : r.Paid b w U δ y)
    (le : ((Fintype.card (ThetaLimit n) : ℝ) + 3) * δ ≤ ε)
    (thin : w.ScaleBounded (P.job d.d)) (sized : (P.job d.d).plan.Sized w.rack) :
    MonodromyApproximation b G r.g.E r.F y U ε := by
  refine ⟨thin, sized, fun arc => ((h.total arc).mono le).dist_le, fun x hx z hz => ?_⟩
  have e : δ ≤ ε := (le_mul_of_one_le_left h.pos.le (by
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card (ThetaLimit n))])).trans le
  exact ((h.ticket true _ w_avail).still x hx z hz).mono fun _ hi => hi.trans e

end Run

end OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction
