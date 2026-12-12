module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.RaisingOperators
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Calibration
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.CauchyBound
public import OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Basic
import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.RootCovers
import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.TransvectionReturns
import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Cost
import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Scale
import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Displacement
import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Travel
import OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Monodromy
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.JetBounds
import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Relabel

/-!
# Construction of grade-raising operators

Kummer covers realize marking changes by monodromy. The height and leakage bounds
control the resulting arithmetic operators. Block dilation extends the operators to
involutions while controlling their displacement on recorded states.

The estimates use meromorphic transport, the sampling results in `Schanuel.PathProfiles`,
and the displacement bounds in `Schanuel.PathCalibration`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison

open OAI.NumberTheory.Transcendence.Schanuel Filter
open Leakage PathTransport OAI.NumberTheory.Transcendence.Schanuel.Calibration
open scoped Topology Kronecker Matrix.Norms.L2Operator

namespace Raising

/-! ## Cost of a Kummer trip -/

open Kummer

section
variable {p : Plan} {D : ℕ → ℕ → ℕ+} {η : ℝ}

lemma countD (w : Waist p) (modes : ∀ n, Modes p n η (D n)) :
    p.Bounded (fun n b => p.t n b * w.S n * (D n b : ℝ)) := by
  refine ⟨η + 1, ?_⟩
  filter_upwards [(H_ratio_grows p).eventually (eventually_ge_atTop 1)] with n hn
  filter_upwards [(modes n).eventually (ge_mem_nhds (lt_add_one η))] with b hb
  rw [mul_right_comm]
  apply le_trans _ hb
  have := p.t_pos n b
  gcongr
  exact (w.S_lt n).le.trans ((one_le_div (p.K_pos n)).mp hn)

lemma afford (kit : Meromorphic.HeightEstimates.{0})
    (w : Waist p) (X : Rack)
    (modes : ∀ n, Modes p n η (D n))
    {M : ℕ} [NeZero M] (m : Mooring M)
    {N : ℕ → ℕ} (T : ∀ n, RootCover (N n))
    (fits : ∀ᶠ n in p.U, Real.log (T n).A.deg ≤ p.h n)
    (c : ∀ n b, Code (N n) (X n b)) (ζ : ℕ → ℂ) :
    Affordable w ((modeRack D).prod X)
      (fun n b => (T n).rail (c n b) m (ζ n) (D n b)) := by
  obtain ⟨C,hC,h⟩ := ticket kit m
  choose B hB pay using fun n => h (T n)
  have cpos := zero_le_one.trans hC
  refine ⟨fun _ _ => 0, fun n b => (B n + C * D n b) * p.h n ^ 2, ?_, ?_, ?_⟩
  · simpa using Plan.Bounded.const (p := p) 0
  · simp only [add_mul, mul_assoc C]
    exact (Plan.Cheap.constCloud _).add
      ((cheap_height_sq w (countD w modes)).const_mul cpos)
  · filter_upwards [fits, p.h_grows.eventually (eventually_ge_atTop 3)] with n log high
    have := hB n
    exact Eventually.of_forall fun b => (pay n _ _ _ _).mono le_rfl
      (mul_le_mul_of_nonneg_left (by nlinarith only [high, log]) (by positivity))

end

/-! ## Short trip traces a marking change -/

open Presentation PathCalibration

lemma traces {ι : Type} {w : ThermalScale ι} {V : ThermalReg w}
    (sheetTransport : Meromorphic.TransportEstimates.{0}) {M N : ℕ} [NeZero N]
    (T : RootCover N) (c : ∀ i, Code N (V i)) (χ : (ZMod N)ˣ)
    (fine : Fine M)
    {η h : ℝ} {D : ι → ℕ} (tune : Tuned w D η h) :
    ExpClose w (fun i => T.travel (c i) M χ (D i))
      (fun i => 1 ⊗ₖ ((c i).mark 1 (-χ⁻¹.val)).pmat ℂ) := by
  let e i := (c i).mark 1 (-χ⁻¹.val)
  let x i := T.port (c i) M χ 0
  let y i := T.geo (c i) M χ 0 (knot M 1)
  have hop : ExpClose w (fun i => Meromorphic.exactTransport (x i) (y i) (D i)) (fun _ => 1) := by
    have neg : -1 * η / h < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos neg_one_lt_zero tune.1) tune.2.1
    refine ExpClose.of_error neg (bound_one w)
      (tune.short_bound sheetTransport T.pos le_rfl
        (.of_forall fun i => core (by simp [knot_zero]))
        (.of_forall fun i => ?_)
        (.of_forall fun i => T.geo_move _ _ _ _ _ _ ?_))
    · simpa only [x, y, RootCover.port, RootCover.geo_z, knot_zero, Complex.exp_zero, mul_one]
        using fine.short
    · simpa only [knot_zero, dist_zero_right] using fine.norm
  refine ((ExpClose.refl (bound_mode_pmat w _ e)).mul hop).congr
    (.of_forall fun i => ?_) (.of_forall fun i => mul_one _)
  have shift : T.port (c i) M χ 1 = (y i).shift (e i) := by
    simpa using T.geo_shift (c i) M χ 1 (knot M 1) 0
  rw [RootCover.travel, shift, ← (T.port (c i) M χ 0).shift_one,
    Meromorphic.exactTransport_shift, Equiv.reindex_pmat, Equiv.pmat_prodCongr, Equiv.pmat_refl]
  rw [show (Equiv.prodCongr (.refl (Fin (D i))) (1 : Equiv.Perm (V i))).symm = 1 from rfl,
    Equiv.pmat_one, mul_one]

/-! ## Displacement after block dilation

If a cheap implementation traces an involution and has low leakage,
its block dilation gives an involution with small displacement.
-/

open Circuit CAT
variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {job : OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationProblem p} {s : MeasurementStage job}

lemma tracesWithSmallDisplacement_of_leakage [ShearLaws] (b : MeasurementData s) (X M : Rack)
    (y : b.Strip X) (ε : ℝ) {r : ℝ} (small : 3*r ≤ ε)
    (e : ∀ i n, Equiv.Perm (X (s.f.n i) n)) (invol : ∀ i n, e i n * e i n = 1)
    {A : Raw (M.prod X)} (cheap : Affordable s.w (M.prod X) A)
    (a : ∀ i, PostMat ((M.prod X).post job.plan (s.f.n i)))
    (bind : ∀ᶠ i in s.f.V, ∀ᶠ n in cloud, ∀ z,
      MatrixHeight.run (s.f.σ i () n) z (A (s.f.n i) n) = a i n)
    (tr : ∀ i, ExpClose (job.plan.sky (s.f.n i)) (a i) (fun n => 1 ⊗ₖ (e i n).pmat ℂ))
    (leak : ∀ᶠ i in s.f.V, ∀ᶠ n in hyperfilter ℕ,
      let x := (b.engine i).cold (M.post job.plan (s.f.n i)) ⊠ (y i).rep n
      (b.engine i).pal.leak x x (a i) ≤ r) :
    TracesWithSmallDisplacement b X (doubles M) y ε e := by
  choose g mat disp using fun i =>
    exists_blockDilation (b.engine i).pal (M := M.post job.plan (s.f.n i))
      (A := X.post job.plan (s.f.n i)) (tr i).left.moderate
  refine ⟨g, ⟨_, cheap.usable_blockDilation, ?_⟩, ?_⟩
  · filter_upwards [bind] with i h _ θ
    filter_upwards [h] with n h
    refine (mat i n).trans ?_
    rw [← h (Phase.z (s.w.S (s.f.n i)) (θ n))]
    exact (OAI.Analysis.BlockShear.blockDilation_map ..).symm
  · filter_upwards [leak] with i h
    constructor
    · have hc := StateLimit.lim_pure (b.engine i)
        ((b.engine i).cold ((doubles M).post job.plan (s.f.n i)))
      have lim := hc.pack (y i).lim_rep
      exact le_of_tendsto ((lim.run (g i)).dist lim)
        (h.mono fun _ k => (disp i _).trans
          ((mul_le_mul_of_nonneg_left k (by norm_num)).trans small))
    · exact ((tr i).blockDilation_close (.of_forall (invol i))).1.congr
        (.of_forall fun n => (mat i n).symm) (.of_forall fun _ => rfl)

/-! ## Asymptotic disk height bounds -/

open MovingFlags

abbrev haze (s : MeasurementStage job) (i : s.f.I) := H job.plan (s.f.n i)

lemma high (s : MeasurementStage job) (c : ℝ) : ∀ᶠ i in s.f.V, c ≤ haze s i :=
  ((H_grows job.plan).comp s.f.tendsto).eventually (eventually_ge_atTop c)

lemma fades (c : ℂ) {x : s.f.I → ℂ}
    (h : ∀ᶠ i in s.f.V, ‖x i‖ ≤ Real.exp (-haze s i)) :
    s.K.Tiny (seqGerm s.f.V (fun i => c * x i)) := by
  refine (s.K.sub_const c).toMild.mul_tiny ((s.K.tiny_seqGerm x).mpr (fun t _ => ?_))
  filter_upwards [h,
    ((H_ratio_grows job.plan).comp s.f.tendsto).eventually (eventually_ge_atTop t)]
    with i hi r
  exact hi.trans (Real.exp_le_exp.mpr <| by
    rw [neg_mul]; exact neg_le_neg ((le_div_iff₀ (job.plan.K_pos _)).mp r))

lemma low (s : MeasurementStage job) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in s.f.V, c * haze s i ≤ ε * (s.K.height i * Real.log (s.K.height i)) := by
  filter_upwards [(Real.tendsto_sqrt_atTop.comp s.K.log.grows).eventually
    (eventually_ge_atTop (c/ε))] with i hi
  refine (mul_le_mul_of_nonneg_right ((div_le_iff₀' hε).mp hi)
    (H_pos job.plan (s.f.n i)).le).trans_eq ?_
  dsimp only [Function.comp_apply, LogScale.log, H]
  rw [mul_assoc, mul_left_comm (Real.sqrt _), Real.mul_self_sqrt (job.plan.log_K_pos _).le]

/-! ## Kummer covers with transvection matrices -/

open Matrix MatrixModels Transvection
open scoped Alphabet

variable {d L : ℕ} (j : Fin d)
local notation "Slots" => Fin (d+1)

abbrev order (s : MeasurementStage job) (L n : ℕ) := L ^ MatrixModels.depth L (s.bits n)

abbrev register (s : MeasurementStage job) (d : ℕ) (i : s.f.I) :=
  (s.words (Fin (d+1))).post job.plan (s.f.n i)

variable (d) in
def send (s : MeasurementStage job) (n b : ℕ) :
    Equiv.Perm (s.wordsBase Slots n) →* Equiv.Perm (s.words Slots n b) where
  toFun := Equiv.arrowCongr (.refl (OAI.NumberTheory.Transcendence.Schanuel.Calibration.Site b))
  map_one' := rfl
  map_mul' _ _ := rfl

variable (L) in
def code (s : MeasurementStage job) (n b : ℕ) :
    Code (order s L n) (s.words Slots n b) where
  mark a h := send d s n b (fly (signedTransvection j a h))
  add a h k := by rw [signedTransvection_add, map_mul, map_mul]

variable (q : CyclotomicMarking s L)
variable (T : ∀ n, RootCover (order s L n))

def endpointFamily (M a : ℕ) (i : s.f.I) :
    EndpointFamily (T (s.f.n i)).A (register s d i) :=
  fun b => (T _).port (code L j s _ b) M (q.χ i) a

local notation "cexp" => Complex.exp

lemma nearMarking (M a : ℕ) (i : s.f.I) :
    NearMarking (haze s i) (cexp (knot M a)) (endpointFamily j q T M a i) :=
  nearMarking_of_tendsto _ tendsto_const_nhds

/-! ## Return voyage -/

open Cylinder

variable {M a : ℕ} {C ω : ℝ}

abbrev Return (s : MeasurementStage job) (C ω : ℝ) (M a : ℕ) (i : s.f.I) (z : ℂ) :=
  Turn.Disk C ω (haze s i) (knot M 0) (knot M a) z

/-- Data for a thermal test on a return. -/
structure Note (s : MeasurementStage job) (d : ℕ) (i : s.f.I) where
  f : ℂ → ℂ
  turn : Circle → ℤ
  mask : Mask (register s d i)

instance (i : s.f.I) : Nonempty (Note s d i) :=
  ⟨⟨0,0,∅,1,by simp,by simp⟩⟩

variable {i : s.f.I} {z : ℂ}

def note (u : Return s C ω M a i z) : Note s d i where
  f := u.f
  turn := u.turn
  mask := {
    good := u.good
    perm w b := send d s _ b (move j q a i (M * u.turn w - a))
    locally_eq w h := (u.locally_eq w h).mono fun _ k => ⟨k.1, by rw [k.2]⟩
    finite := (Set.finite_range (fun e b => send d s (s.f.n i) b e)).subset
      fun _ ⟨_,_,he⟩ => ⟨_,he⟩
  }

variable [Fact L.Prime]

lemma voyage (u : Return s C ω M a i z) (high : 4 ≤ haze s i) :
    MarkedDisk (haze s i) (cexp (knot M 0)) (endpointFamily j q T M 0 i) (endpointFamily j q T M a i)
      z (note j q u).mask (fun w => cexp (u.f w)) := by
  refine ⟨fun w h => (u.analytic w h).cexp, u.center, fun w _ => (down _).property,
    u.away, u.close, .of_forall fun b => ?_⟩
  refine ⟨fun w => (T _).geo (code L j s _ b) M (q.χ i) a (u.f w),
    fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro w h
    filter_upwards [Metric.tendsto_nhds.mp (u.analytic w h).continuousAt _
      (by norm_num : (0:ℝ) < 1/2)] with w' h'
    exact ((T _).geo_move _ _ _ _ _ _ h').symm
  · exact ((T _).geo_move _ _ _ _ _ _ (u.start.trans_lt (Turn.small high))).symm
  · intro w h
    have near := (u.hit w h).trans_lt (Turn.small high)
    rw [← RootCover.geo_move _ _ _ _ _ _ _ near, RootCover.geo_shift, Meromorphic.Point.shift_move]
    dsimp only [note, move]
    push_cast
    rfl

/-! ## Thermal test from a note -/

open Metric

def OnKey (C ω : ℝ) (M a : ℕ) (i : s.f.I) (x : Note s d i) : Prop :=
  ∃ z, ∃ u : Return s C ω M a i z, x = note j q u

def slope (M a : ℕ) : ℂ := (-1)^a * M / tatePeriod

omit [StateSpace.Facts] in
lemma error [NeZero M] (a : ℕ) (w : ℂ) (n : ℤ) :
    (-1)^a * ((↑M * n - a : ℤ) : ℂ) - slope M a * (w - knot M a) =
      slope M a * (knot M 0 + n * tatePeriod - w) := by
  rw [knot_zero, knot, slope]
  push_cast
  have h := NeZero.ne (M : ℂ)
  field_simp
  ring

variable [HasMatrixPermutationModels] [Recenter.Laws]
variable {m : ℕ}

lemma dialog (b : MeasurementData s) [NeZero M] (bound : m+d ≤ s.N)
    (x : ∀ i, Note s d i) (hx : ∀ᶠ i in s.f.V, OnKey j q C ω M a i (x i)) :
    b.ReturnTest (s.wordsBase Slots) 1 (Transvection.gradedTateProfile d q m) (Transvection.gradedTateProfile d q m)
      (fun i => (x i).mask) ω := by
  let β := slope M a
  refine Transvection.returnTest_of_analytic j q b m a bound (fun i w => β * ((x i).f w - knot M a))
    ?_ ?_ (fades _ ?_) _ _ ?_ ?_
  · filter_upwards [hx] with i hi
    obtain ⟨z,u,e⟩ := hi
    rw [e]
    exact analyticOnNhd_const.mul (u.analytic.sub analyticOnNhd_const)
  · intro ε h
    filter_upwards [hx, high s ‖knot M a‖, low s (‖β‖ * (C+1)) h] with i hi k lo w hw
    obtain ⟨z,u,e⟩ := hi
    refine le_trans ?_ lo
    rw [e, norm_mul, mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le ..).trans (add_le_add (u.bound w hw) k)) (norm_nonneg _)
  · filter_upwards [hx] with i hi
    obtain ⟨z,u,e⟩ := hi
    rw [e, ← dist_eq_norm_sub]
    exact u.start
  · filter_upwards [hx] with i hi
    obtain ⟨z,u,e⟩ := hi
    rw [e]
    exact u.small_bad
  · intro w hw
    refine ⟨fun i => M * (x i).turn (w i) - a, ?_, ?_⟩
    · simp only [β, error]
      apply fades
      filter_upwards [hx, hw] with i hi good
      obtain ⟨z,u,e⟩ := hi
      rw [e] at good
      rw [e, ← dist_eq_norm_sub, dist_comm]
      exact u.hit _ good
    · filter_upwards [hx] with i hi
      obtain ⟨z,u,e⟩ := hi
      rw [e]
      rfl

/-! ## Leakage -/

variable [NeZero M] {b : MeasurementData s}

lemma ports {η t r B ζ : ℝ} (cyl : DiskReturn.CylinderReturns)
    (bound : m+d ≤ s.N)
    {y} (tape : b.Records (s.wordsBase Slots) (Transvection.gradedTateProfile d q m) y)
    (screen : b.Screen (s.wordsBase Slots) 1 η t r B ζ ω) :
    ∀ᶠ i in s.f.V, Ports (haze s i) (cexp (knot M 0)) (cexp (knot M 1))
      (endpointFamily j q T M 0 i) (endpointFamily j q T M 1 i)
      (fun _ mask => mask.LiftSuccess (y i) (y i) B (ω/2) ω) := by
  obtain ⟨C,-,go⟩ := Turn.disks cyl ω screen.quotas.omega_pos
  have test (a : ℕ) : ∀ᶠ i in s.f.V, ∀ x, OnKey j q C ω M a i x →
      x.mask.LiftSuccess (y i) (y i) B (ω/2) ω :=
    MeasurementData.uniform_map fun x hx => screen.liftSuccess tape tape (dialog j q b bound x hx)
  filter_upwards [test 0, test 1, high s 4, high s (2*‖knot M 1‖)] with i src tgt hi k
  have k1 : ‖knot M 1‖ ≤ haze s i / 2 := by linarith
  have k0 : ‖knot M 0‖ ≤ haze s i / 2 := by rw [knot_zero, norm_zero]; linarith
  refine ⟨hi, core (by linarith), core (by linarith), nearMarking .., nearMarking .., ?_, ?_⟩
  · intro z near far
    obtain ⟨u⟩ := go _ hi _ _ z k0 k0 near far
    exact ⟨_,_, src _ ⟨z,u,rfl⟩, voyage j q T u hi⟩
  · intro z near far
    obtain ⟨u⟩ := go _ hi _ _ z k0 k1 near far
    exact ⟨_,_, tgt _ ⟨z,u,rfl⟩, voyage j q T u hi⟩

variable {η : ℝ} [ShearLaws] [CauchyBound]

def ride (M : ℕ) (D : ℕ → ℕ → ℕ+) (i : s.f.I) :
    PostMat (((modeRack D).prod (s.words Slots)).post job.plan (s.f.n i)) :=
  fun n => (T _).travel (code L j s _ n) M (q.χ i) (D (s.f.n i) n)

lemma leak (diskCalibration : DiskCalibration) (cyl : DiskReturn.CylinderReturns)
    {D : ℕ → ℕ → ℕ+} (modes : ∀ n, Modes job.plan n η (D n)) (hη : 0 < η)
    (bound : m+d ≤ s.N)
    {y} (tape : b.Records (s.wordsBase Slots) (Transvection.gradedTateProfile d q m) y) :
    ∀ᶠ i in s.f.V, ∀ᶠ n in hyperfilter ℕ,
      let x := (b.engine i).cold ((modeRack D).post job.plan (s.f.n i)) ⊠ (y i).rep n
      (b.engine i).pal.leak x x (ride j q T M D i) ≤ 10^6 * (η/2) := by
  obtain ⟨t,r,B,ζ,ω,screen⟩ :=
    b.screening (s.wordsBase Slots) (s.bus_bdd Slots) 1 _ (half_pos hη)
  filter_upwards [ports j q T (M := M) cyl bound tape screen, screen.short tape,
    screen.deep tape] with i port sh dp
  exact PathProfiles.cold_gate diskCalibration (b.engine i).tailed (T _).pos
    ((modes (s.f.n i)).tuned hη) screen.quotas sh dp
    (by simpa only [ite_self] using port)
    port.nearX.drift port.nearY.drift (y i).lim_rep (y i).lim_rep

/-! ## Putting together -/

theorem hasGradeRaisingOperators (diskCalibration : DiskCalibration) (cyl : DiskReturn.CylinderReturns)
    (sheetTransport : Meromorphic.TransportEstimates.{0}) (kit : Meromorphic.HeightEstimates.{0})
    {y} (tape : b.Records (s.wordsBase Slots) (Transvection.gradedTateProfile d q m) y)
    (bound : m+d ≤ s.N) :
    HasGradeRaisingOperators b L d y := by
  -- macro-indexed Kummer covers
  let T n := Classical.choice (exists_root_cover (order s L n))
  have fits : ∀ᶠ n in job.plan.U, Real.log (T n).A.deg ≤ job.plan.h n := by
    filter_upwards [(Specialization.fitsBand job.plan s.R).log 2] with n h
    exact h _ ((T n).bound.trans (Nat.pow_le_pow_left (pow_depth_le L _) 2))
  -- arithmetic endpoint
  obtain ⟨M,nz,hM⟩ := fine
  obtain ⟨endPt,hits⟩ := moor M (s.f.V.bind fun i => cloud.map (s.f.σ i ()))
  change ∀ᶠ i in s.f.V, ∀ᶠ n in cloud, endPt.Hit (s.f.σ i () n) at hits
  -- modes
  intro ε hε
  let η := ε / (2 * 10^6)
  have hη : 0 < η := by unfold η; positivity
  have small : 3 * (10^6 * (η/2)) ≤ ε := by unfold η; linarith
  choose D modes using fun n => exists_modes job.plan n hη
  refine ⟨mode2Rack D, sized_mode2Rack (.of_forall modes), fun j => ?_⟩
  -- Grade-raising involution
  refine ⟨fun i => signedTransvection j 1 (-(q.χ i)⁻¹.val), fun i => signedTransvection_one_mul_self ..,
    fun i v h => hasLeadingUnitAt_signedTransvection j h _ (Units.isUnit _).neg, ?_⟩
  -- Control displacement after block dilation
  refine tracesWithSmallDisplacement_of_leakage b _ (modeRack D) y ε small
    (fun i n => send d s _ n (fly (signedTransvection j 1 (-(q.χ i)⁻¹.val)))) ?_
    (afford kit s.w _ modes endPt T fits (code L j s) q.ζ)
    (ride j q T M D) ?_ ?_
    (leak j q T diskCalibration cyl modes hη bound tape)
  · intro i n
    rw [← map_mul, ← map_mul, signedTransvection_one_mul_self, map_one, map_one]
  · filter_upwards [hits, q.agree] with i h k
    filter_upwards [h,k] with n hm hχ z
    exact (T _).run _ kit _ hm _ _ (q.primitive _) hχ _ z
  · intro i
    exact traces (V := register s d i) sheetTransport (T _) (code L j s _) (q.χ i) hM
      ((modes (s.f.n i)).tuned hη)

end Raising

public theorem RaisingOperators.of_kummerCovers [MatrixModels.HasMatrixPermutationModels] [ShearLaws] [CauchyBound]
    (diskCalibration : DiskCalibration) (cyl : DiskReturn.CylinderReturns)
    (sheetTransport : Meromorphic.TransportEstimates.{0}) (kit : Meromorphic.HeightEstimates.{0}) : RaisingOperators := by
  constructor
  intro p _ _ job s _ b L _ q m d bound y tape
  exact Raising.hasGradeRaisingOperators q diskCalibration cyl sheetTransport kit tape bound

end OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison
