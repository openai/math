module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction.Statement
public import OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction.PathComposition
public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.CauchyBounds
public import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.ReturnTests
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.TransportComposition
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagHeightBounds
import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Displacement
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.OperatorBounds

/-!
# Bidirectional Fourier transport of flags

Cauchy bounds in both directions give displacement estimates for the actual jet transitions. The
resulting local transports match the arithmetic Fourier frames and can be composed along the
path.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Leakage CAT Filter Matrix TorusPaths
open scoped Topology Matrix.Norms.L2Operator

/-! ## Transport at a fixed scale -/

section
variable {ι : Type} {w : ThermalScale ι}

/-- Return masks indexed by pairs of endpoint choices. -/
abbrev ReturnMasks (V : ThermalReg w) := Bool → Bool → Finset (Mask V)

/-- Cauchy estimates for motion in both directions. -/
structure BidirectionalCauchyData (V : ThermalReg w) (D : ι → ℕ) (η H : ℝ)
    (m : ReturnMasks V) (M N : ∀ i, ModeMat (V i) (D i)) : Prop where
  forward : Nonempty (AnalyticData V D (fun _ => ⊤) η H (m false) M)
  backward : Nonempty (AnalyticData V D (fun _ => ⊤) η H (fun b => m true (!b)) N)

abbrev JetRegister (V : ThermalReg w) (D : ι → ℕ) [∀ i, NeZero (D i)] :=
  mode w D ◇ V

variable {V : ThermalReg w} {D : ι → ℕ} [∀ i, NeZero (D i)]
  {η H : ℝ} {m : ReturnMasks V}

lemma BidirectionalCauchyData.exists_matrixIso [CauchyBound] (tune : Tuned w D η H)
    (g : ∀ i, GL (Fin (D i) × V i) ℂ)
    (h : BidirectionalCauchyData V D η H m (fun i => (g i).val) (fun i => (g i)⁻¹.val))
    (small : Tendsto (fun i => w.temp i * Real.log ‖(g i).val.det‖ / Fintype.card
      (Fin (D i) × V i)) w.U (𝓝 0)) :
    ∃ d : JetRegister V D ⇝ JetRegister V D, BidirectionalCauchyData V D η H m d.mat d.back ∧
      (∀ i, evalGL i d = g i) := by
  obtain ⟨C, hC⟩ := exists_gt (10000*η)
  refine ⟨⟨_,_,?_⟩, h, fun i => Units.ext rfl⟩
  exact MatrixIso.OK.of_operator_bounds (JetRegister V D) _ _ (fun i => Units.mul_inv (g i))
    ⟨C, (CauchyBound.bound h.forward.some tune C hC).and
      (CauchyBound.bound h.backward.some tune C hC)⟩ small

variable [CauchyBound] [ShearLaws]

lemma BidirectionalCauchyData.dist_run_le {d : JetRegister V D ⇝ JetRegister V D} (h : BidirectionalCauchyData V D η H m d.mat d.back)
    {E : ThermalSystem w} [E.Kit] (x : Bool → StateLimit E V)
    {t T B ζ τ : ℝ}
    (tune : Tuned w D η H) (q : ErrorBudget η t T (B*2) ζ τ τ)
    (short : ∀ a, tailNorm (StateLimit.cold _ _) (x a) t ≤ η/2)
    (deep : ∀ a, tailNorm (StateLimit.cold _ _) (x a) T ≤ ζ/2)
    (liftSuccess : ∀ a b, ∀ z ∈ m a b, z.LiftSuccess (x a) (x b) B (τ/2) τ) :
    dist (run d (StateLimit.cold E (mode w D) ⊠ x false))
      (StateLimit.cold E (mode w D) ⊠ x true) ≤ 3 * 10^6 * η := by
  suffices step : ∀ᶠ n in hyperfilter ℕ,
      dist (run d (E.cold (mode w D) ⊠ (x false).rep n))
        (E.cold (mode w D) ⊠ (x true).rep n) ≤ 3 * 10^6 * η by
    have lim a := (StateLimit.lim_pure E (E.cold (mode w D))).pack (x a).lim_rep
    exact le_of_tendsto (((lim false).run d).dist (lim true)) step
  have per (a : Bool) (f : Bool → Bool) (ff : f false = a)
      {target : ∀ i, ModeMat (V i) (D i)}
      (blue : Nonempty (AnalyticData V D (fun _ => ⊤) η H (fun b => m a (f b)) target)) :
      ∀ᶠ n in hyperfilter ℕ, E.pal.leak
        (E.cold (mode w D) ⊠ (x a).rep n)
        (E.cold (mode w D) ⊠ (x (f true)).rep n)
        target ≤ 10^6 * η := by
    have k := E.pal.eventually_estimate E.tailed q (menu := fun b => m a (f b))
      ((tailNorm_comm ..).trans_le (short a)) ((tailNorm_comm ..).trans_le (deep a)) (by
        rw [mul_div_cancel_right₀ _ two_ne_zero]
        intro b z hz
        have e : (if b then x (f true) else x a) = x (f b) := by cases b <;> simp [ff]
        rw [e]
        exact liftSuccess _ _ z hz)
      (StateLimit.lim_pure E _) (x a).lim_rep (x (f true)).lim_rep
    exact k.mono fun n hn => hn blue.some tune (.cold _ _)
  filter_upwards [per false id rfl h.forward, per true Bool.not rfl h.backward]
    with n h₁ h₂
  apply (PathCalibration.dist_run_le_leak_cross E.pal _ _ d
    (CauchyBound.bound h.forward.some tune).moderate
    (CauchyBound.bound h.backward.some tune).moderate).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂).trans
    (le_of_eq (by ring))

end

open Polylogarithm Polylogarithm.Shape

lemma exists_bidirectional_transport [CauchyBound] (estimate : FourierFrames.CauchyTransportEstimates)
    {ι : Type} {w : ThermalScale ι} {s : Shape} {N : ℕ} [NeZero N]
    (c : s.Code) (i : s.Q) (V : ThermalReg w) (p : FourierFrames.Action s N V)
    (D : ι → ℕ) [∀ a, NeZero (D a)] (x : Bool → ι → s.Q → ℂ)
    (m : Bool → Bool → Finset (s.Label c i N)) (η H : ℝ)
    (hH : 100 ≤ H) (tune : Tuned w D η H)
    (size : ∀ a, ∀ᶠ j in w.U, ‖spin (x a j i)‖ ≤ Real.exp H)
    (fetch : ∀ a b, ∃ B, ∀ᶠ j in w.U, HasLogDisks H B (m a b) (x a j) (x b j)) :
    ∃ d : JetRegister V D ⇝ JetRegister V D,
      BidirectionalCauchyData V D η H (fun a b => FourierFrames.masks p (m a b)) d.mat d.back ∧
      (∀ j, evalGL j d = FourierFrames.torusTransport c i (D j) (p j) (x false j) (x true j)) := by
  choose B hB using fetch
  have row (f : Bool → Bool) :=
    let a := f false
    let b := f true
    estimate c i V p D (x a) (x b) (fun d => m a (f d)) η H
      (max 1 (max (B a a) (B a b))) hH (le_max_left ..) tune (by
        filter_upwards [size a, size b, hB a a, hB a b] with j sa sb ha hb
        exact ⟨sa, sb, ha.mono ((le_max_left ..).trans (le_max_right ..)),
          hb.mono ((le_max_right ..).trans (le_max_right ..))⟩)
  refine BidirectionalCauchyData.exists_matrixIso tune _ ⟨(row id).1, ?_⟩ (row id).2
  simp_rw [FourierFrames.torusTransport, FourierFrames.rootTransport_inv _ _ (spin_primitive N)]
  exact (row Bool.not).1

/-! ## Parameters at a stage -/

open ModelComparison MatrixModels OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

variable [StateSpace.Facts] [Recenter.Laws]

section
variable {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p} {s : MeasurementStage j} {b : MeasurementData s} {sh : Shape}
variable {U cost : ℝ}

/-- One schedule, for all the hops. -/
structure MeasurementSystem (b : MeasurementData s) (sh : Shape) (U cost : ℝ) where
  η : ℝ
  t : ℝ
  T : ℝ
  B : ℝ
  ζ : ℝ
  τ : ℝ
  w : WidthProfile
  large : 1 ≤ U
  fee : 3 * 10^6 * η ≤ cost
  screen : b.Screen (s.wordsBase sh.Wire) U η t T B ζ τ
  tune (i) : Tuned (j.plan.sky (s.f.n i)) (w.width (s.f.n i)) η (height s i)
  thin : w.ScaleBounded j
  sized : j.plan.Sized w.rack

lemma schedule (b : MeasurementData s) (sh : Shape) (large : 1 ≤ U) (pos : 0 < cost) :
    Nonempty (MeasurementSystem b sh U cost) := by
  let η := min (1/2) (cost / (3*10^6))
  have hη : 0 < η := by unfold η; positivity
  have fee : 3 * 10^6 * η ≤ cost := (le_div_iff₀' (by norm_num)).mp (min_le_right ..)
  obtain ⟨t, T, B, ζ, τ, screen⟩ := b.screening (s.wordsBase sh.Wire)
    (s.bus_bdd sh.Wire) U η hη
  choose n hn using fun m =>
    exists_tuned_dyadic (j.plan.sky m) hη (pow_pos (j.plan.K_pos m) 5)
  let w : WidthProfile := { width := fun m a => 2 ^ n m a }
  change ∀ m, Tuned _ (w.width m) _ _ at hn
  refine ⟨_,_,_,_,_,_,w,large,fee,screen,fun i => hn (s.f.n i),?_,?_⟩
  · have h : 4*η ≤ 2 := by linarith only [show η ≤ 1/2 from min_le_left ..]
    exact .of_forall fun m => (hn m).2.2.mono fun a ha =>
      (le_div_iff₀ (hn m).2.1).mpr (ha.2.trans h)
  · refine OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.Budget.bounded (.tiny (.of_forall fun m => ?_))
    have l : Tendsto (fun a => j.plan.t m a * Real.log (w.width m a))
        OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 0) := (hn m).tendsto_log
    have h := ((j.plan.t_small m).mul_const (j.plan.K m ^ 2)).mul l
    rw [mul_zero] at h
    refine h.congr fun a => ?_
    have e : w.rack.dim m a = (w.width m a : ℝ) :=
      congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_fin _)
    rw [e]
    ring

/-! ## Single hops -/

abbrev bay (s : MeasurementStage j) (sh : Shape) (i) :=
  (s.words sh.Wire).post j.plan (s.f.n i)

abbrev rep (s : MeasurementStage j) (sh : Shape) (L : ℕ) [Fact L.Prime] (i) :
    FourierFrames.Action sh (s.rootsOfUnityOrder L (s.f.n i)) (bay s sh i) :=
  (view s L sh).act (s.f.n i)

namespace MeasurementSystem

variable (q : MeasurementSystem b sh U cost) {L : ℕ} [Fact L.Prime]
  {g : Gauge s sh} {h : Hop s sh} {C : ℕ}

/-- Leakage-blueprint condition on one outer index;
witness menus needn't be uniform in outer index. -/
def Blue (g : Gauge s sh) (h : Hop s sh) (L : ℕ) [Fact L.Prime]
    (i) (d : LegDoor s sh q.w i) : Prop :=
  ∃ m : ReturnMasks (bay s sh i),
    BidirectionalCauchyData (bay s sh i) (q.w.width (s.f.n i)) q.η (height s i) m d.mat d.back ∧
    (∀ a z, ∀ mask ∈ m a z, ∃ t : h.tag L i,
      h.tests g q.τ a z i t ∧ FourierFrames.stitch (rep s sh L i) t = mask)

set_option synthInstance.maxSize 512 in
/-- Actual frame transports. -/
def Exact (h : Hop s sh) (L : ℕ) [Fact L.Prime] (i) (d : LegDoor s sh q.w i) : Prop :=
  ∀ r, evalGL r d = FourierFrames.torusTransport (h.code i) h.dir (q.w.width (s.f.n i) r)
    (rep s sh L i r) (h.actual false i r) (h.actual true i r)

lemma doors [CauchyBound] (estimate : FourierFrames.CauchyTransportEstimates) (r : h.Rated C) (sea : g.Seaworthy C) :
    ∀ᶠ i in s.f.V, ∃ d : LegDoor s sh q.w i, q.Blue g h L i d ∧ q.Exact h L i d := by
  have size : ∀ᶠ i in s.f.V, ∀ a, ∀ᶠ n in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud,
      ‖spin (h.actual a i n h.dir)‖ ≤ Real.exp (height s i) := by
    refine eventually_all.mpr fun a => ?_
    filter_upwards [r.port a, r.drift a] with i hp hd
    have pos : 0 < height s i := pow_pos (s.clock.k_pos i) _
    exact ((spin_ana _).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp hd h.dir)).norm.eventually (ge_mem_nhds
        (((hp.anchorage pos.le).spin_upper h.dir).trans_lt
          (Real.exp_lt_exp.mpr (by linarith only [pos]))))
  filter_upwards [(height_grows s).eventually (eventually_ge_atTop 100), size,
    eventually_all.mpr fun a => eventually_all.mpr
      (r.menu (L := L) sea q.screen.quotas.tau_pos a)] with i hi size menu
  choose m B hm using menu
  obtain ⟨d, dup, e⟩ := exists_bidirectional_transport estimate (h.code i) h.dir _ (rep s sh L i) _
    (fun a => h.actual a i) m _ _ hi (q.tune i) size
    (fun a z => ⟨_, (hm a z).2⟩)
  refine ⟨d, ⟨_, dup, fun a z mask hmem => ?_⟩, e⟩
  obtain ⟨t, ht, rfl⟩ := (FourierFrames.mem_masks ..).mp hmem
  exact ⟨t, (hm a z).1 _ ht, rfl⟩

variable [CauchyBound] [ShearLaws] [HasMatrixPermutationModels] {d : Track s sh q.w}

lemma travel (blue : ∀ᶠ i in s.f.V, q.Blue g h L i (d i))
    (x : Bool → Roll s sh)
    (y : Bool → b.Strip (s.words sh.Wire))
    (record : ∀ a, b.RecordsWithin (s.wordsBase _) U (x a) (y a))
    (witness : ∀ a z, ∀ t : ∀ i, h.tag L i,
      (∀ᶠ i in s.f.V, h.tests g q.τ a z i (t i)) →
      ∃ c, b.HasHolomorphicRecordings (s.wordsBase sh.Wire) U c ∧ c 0 = x z ∧
        ∀ u : s.f.I → Circle, (∀ᶠ i in s.f.V, u i ∈ (t i).good) →
          c (rim u) = LimitState.relabel (fun i => fly ((t i).jump (u i))) (x a)) :
    ∀ᶠ i in s.f.V, dist (run (d i) (coach b q.w _ (y false) i))
      (coach b q.w _ (y true) i) ≤ cost := by
  have liftSuccess : ∀ᶠ i in s.f.V, ∀ a z, ∀ t : h.tag L i, h.tests g q.τ a z i t →
      (FourierFrames.stitch (rep s sh L i) t).LiftSuccess (y a i) (y z i) q.B (q.τ/2) q.τ := by
    have : ∀ i, Nonempty (h.tag L i) :=
      fun _ => ⟨⟨∅, 0, 0, fun _ h => h.elim⟩⟩
    refine eventually_all.mpr fun a => eventually_all.mpr fun z =>
      MeasurementData.uniform_map fun t ht =>
        q.screen.liftSuccess (record a) (record z) ?_
    obtain ⟨c, rc, start, exit⟩ := witness a z t ht
    exact ⟨ht.mono (fun _ hi => hi.bad), c, rc, start,
      fun u hu => ⟨_, s.mirrorWidth.quasi_fly _, exit _ hu, .of_forall fun _ => rfl⟩⟩
  filter_upwards [blue, liftSuccess,
    eventually_all.mpr (fun a => q.screen.short (record a)),
    eventually_all.mpr (fun a => q.screen.deep (record a))]
    with i bi gi short deep
  obtain ⟨m, dup, tests⟩ := bi
  refine le_trans (dup.dist_run_le (fun a => y a i) (q.tune i)
    q.screen.quotas short deep ?_) q.fee
  intro a z mask hm
  obtain ⟨t, ht, rfl⟩ := tests a z mask hm
  exact gi a z t ht

lemma ticket (blue : ∀ᶠ i in s.f.V, q.Blue g h L i (d i))
    (r : h.Rated C) (sea : g.Seaworthy C) :
    Ticket b g h L q.w U cost d := by
  refine ⟨⟨g.band (r.fitted sea true), ?_⟩, ?_⟩
  · intro y hy z hz
    refine q.travel blue (h.picture g) (fun a => if a then z else y) ?_ ?_
    · rintro (_ | _)
      · exact hy.mono q.large
      · exact hz.mono q.large
    intro a a' t ht
    obtain ⟨c, disk, start, exit⟩ := r.disk sea t ht
    exact ⟨_, (b.hasHolomorphicRecordings_of_disc _ disk).mono q.large, start, exit⟩
  intro x hx y hy
  refine q.travel blue (fun _ => x) (fun _ => y) (fun _ => hy) ?_
  intro _ _ t _
  exact ⟨_, b.hasHolomorphicRecordings_const _ hy.band, rfl, fun _ _ =>
    (hx _ (.of_forall fun i => (t i).mem_returns _)).symm⟩

lemma issue (estimate : FourierFrames.CauchyTransportEstimates) (r : h.Rated C) (sea : g.Seaworthy C) :
    ∃ d : Track s sh q.w, Ticket b g h L q.w U cost d ∧
      ∀ᶠ i in s.f.V, q.Exact h L i (d i) := by
  let d := fun i => Classical.epsilon (fun d => q.Blue g h L i d ∧ q.Exact h L i d)
  have hd : ∀ᶠ i in s.f.V, q.Blue g h L i (d i) ∧ q.Exact h L i (d i) :=
    (q.doors estimate r sea).mono fun _ hi => Classical.epsilon_spec hi
  exact ⟨_, q.ticket (hd.mono fun _ hi => hi.1) r sea, hd.mono fun _ hi => hi.2⟩

end MeasurementSystem
end

/-! ## Path transport -/

open Calibration

section
variable {p n L : ℕ} [Fact p.Prime] [Fact L.Prime]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel}
variable {G : TwoStageEncoding B d} {s : MeasurementStage (P.job d.d)}
variable [CauchyBound] [ShearLaws] [HasMatrixPermutationModels]

lemma Run.exists_transport (r : Run G s) (estimate : FourierFrames.CauchyTransportEstimates) (b : MeasurementData s)
    (U ε : ℝ) (large : 1 ≤ U) (pos : 0 < ε) :
    ∃ w y, MonodromyApproximation b G r.g.E r.F (w := w) y U ε ∧
      y.MatchesFrames ThetaLimit.v ThetaLimit.w (fun m e => e.selectExceptional (G.code m false) (G.code m true)) r.logs := by
  let N := (Fintype.card (ThetaLimit n) : ℝ) + 3
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨q⟩ := schedule b d.shape large (div_pos pos hN)
  choose! leg hleg using fun arc e he => q.issue (L := L) estimate (r.rated arc e he) r.sea
  let y : TransportFamily (view s L d.shape) q.w := ⟨fun arc i e => leg arc e i⟩
  have paid : r.Paid b q.w U (ε/N) y :=
    ⟨div_pos pos hN, fun arc e he => (hleg arc e he).1⟩
  refine ⟨_, _, paid.landing (mul_div_cancel₀ ε hN.ne').le q.thin q.sized,
    fun arc e he => (hleg arc e he).2.mono fun i hi => ?_⟩
  exact .of_forall hi

end

omit [StateSpace.Facts] [Recenter.Laws] in
theorem of_disk_excursions [CauchyBound] [ShearLaws] [HasMatrixPermutationModels]
    (estimate : FourierFrames.CauchyTransportEstimates) (voyage : MarkedDisk) : FlagConstruction := by
  intro _ _ p n L _ _ D z t tc P B d G
  obtain ⟨C, cap⟩ := G.cap
  obtain ⟨e, he⟩ := voyage d.shape C
  refine ⟨5*e, fun s room F => ?_⟩
  let g : Gauge s d.shape := ⟨e, room⟩
  have sea : g.Seaworthy C :=
    fun ε hε => (height_grows s).eventually (he ε hε)
  constructor
  · let r : Run G s := ⟨g, C, cap, sea, F, _, .of_forall fun _ _ => tendsto_const_nhds⟩
    exact r.tame
  · intro logs drift
    exact Run.exists_transport ⟨g, C, cap, sea, F, logs, drift⟩ estimate

end OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction
