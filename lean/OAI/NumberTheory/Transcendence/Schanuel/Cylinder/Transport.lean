module

public import OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Monodromy
public import OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Holomorphic
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Markings
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.MarkingBound
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.JetBounds
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Jets
import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Averages
import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Relabel

/-! Construction of analytic matrix disks from marked pairs. -/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Turn

open CAT Circuit Presentation Leakage Meromorphic
open Filter Metric Set Equiv
open scoped Matrix.Norms.L2Operator Topology
open Real (exp)
local notation "cexp" => Complex.exp

variable {ι : Type} {w : ThermalScale ι} {P : Pattern w}
variable {A : StateSpace} {X : Type} [Alphabet X] {g : Perm X}
  (T : Tower g) {M ω H : ℝ} {x y z : ℂ}

/-- Simultaneous marking at x for the pattern-replicated action. -/
def Tower.endpointFamily (T : Tower g) (P : Pattern w) (x : ℂ) : EndpointFamily T.cover (P.block X) :=
  fun i => T.pt (P.liftPerm X i) x

lemma Tower.endpointFamily_z (i : ι) : (T.endpointFamily P x i).z = cexp x := T.z _ _

private lemma Tower.flat (i : ι) {f : ℂ → ℂ} {t : ℂ} (hf : AnalyticAt ℂ f t) :
    ∀ᶠ t' in 𝓝 t, T.endpointFamily P (f t') i = (T.endpointFamily P (f t) i).move (cexp (f t')) :=
  (Metric.tendsto_nhds.mp hf.continuousAt _ (by norm_num : (0 : ℝ) < 1 / 2)).mono
    fun _ h => T.move _ _ _ h

private lemma Tower.nearMarking : NearMarking H (cexp x) (T.endpointFamily P x) :=
  .of_forall fun i => by rw [T.endpointFamily_z, dist_self]; positivity

namespace Disk

def mask (s : Disk M ω H x y z) (P : Pattern w) (g : Perm X) : Mask (P.block X) where
  good := s.good
  perm t := P.embedEquiv (g ^ s.turn t)
  locally_eq t ht := (s.locally_eq t ht).mono fun _ h => ⟨h.1, by rw [h.2]⟩
  finite :=
    letI : Finite X := Alphabet.finite
    (finite_range fun e : Perm X => P.embedEquiv e).subset
      fun _ ⟨_, _, eq⟩ => ⟨_, eq⟩

lemma voyage (s : Disk M ω H x y z) (hH : 4 ≤ H) :
    MarkedDisk H (cexp x) (T.endpointFamily P x) (T.endpointFamily P y) z (s.mask P g) (fun t => cexp (s.f t)) := by
  refine ⟨fun t ht => (s.analytic t ht).cexp, s.center, fun _ _ => exp_mem _,
    s.away, s.close, .of_forall fun i => ?_⟩
  refine ⟨_, fun _ _ => T.endpointFamily_z i, fun t ht => T.flat i (s.analytic t ht), ?_, ?_⟩
  · exact T.move _ _ _ (s.start.trans_lt (small hH))
  · intro t ht
    unfold Tower.endpointFamily
    rw [T.move _ _ _ ((s.hit t ht).trans_lt (small hH)), T.shift, Point.shift_move]
    rfl

lemma success (s : Disk M ω H x y z) [AddCommGroup X]
    {B τ d : ℝ} {f : ℂ → A X}
    (diam : ∀ a b : A X, StateSpace.Caps 0 1 a → StateSpace.Caps 0 1 b → dist a b ≤ B)
    (b : Cylindrical d (M * H) H g f)
    (hx : ‖x‖ ≤ M * H) (hy : ‖y‖ ≤ M * H) (hd : d + d ≤ τ) :
    (s.mask P g).Success (f x) (f y) (fun t => run (g ^ s.turn t) (f x)) B τ ω := by
  obtain ⟨l, hl, hw⟩ := b.vertical s.f ⟨s.analytic, s.bound⟩
  refine ⟨s.small_bad, l, ?_, fun t => diam _ _ (hl.caps t) (b.caps x), ?_⟩
  · refine (dist_triangle ..).trans ((add_le_add hw ?_).trans hd)
    have h := b.shift _ _ 0 (s.bound 0 (by simp)) hy (by simpa [dist_eq_norm_sub] using s.start)
    rw [zpow_zero, show run (1 : Perm X) (f y) = _ from run_id (f y)] at h
    exact h
  · intro t ht
    refine (dist_triangle ..).trans ((add_le_add (hl.close t) ?_).trans hd)
    apply b.shift _ _ _ (s.bound _ (by simp)) hx
    rw [sub_sub, ← dist_eq_norm_sub]
    exact s.hit t ht

end Disk

lemma Tower.markedPair [AddCommGroup X] {B τ d : ℝ} {f : ℂ → A X}
    (hH : 4 ≤ H) (hM : 1 ≤ M) (go : HasDisks M ω H)
    (diam : ∀ a b : A X, StateSpace.Caps 0 1 a → StateSpace.Caps 0 1 b →
      dist a b ≤ B * √(Real.log P.k))
    (b : Cylindrical d (M * H) H g f) (hd : d + d ≤ τ * √(Real.log P.k))
    (hx : ‖x‖ ≤ H / 2) (hy : ‖y‖ ≤ H / 2) :
    MarkedPair P H (cexp x) (cexp y) (T.endpointFamily P x) (T.endpointFamily P y) (f x) (f y) B τ ω := by
  have h : H / 2 ≤ H := by linarith
  have mh : H / 2 ≤ M * H := h.trans (le_mul_of_one_le_left (by linarith) hM)
  refine {
    height := hH
    coreX := core (hx.trans h)
    coreY := core (hy.trans h)
    nearX := T.nearMarking
    nearY := T.nearMarking
    fromX := ?_
    fromY := ?_
    start := .of_forall fun _ => (T.mark _ _).subset
    stop := .of_forall fun _ => (T.mark _ _).subset
  }
  · intro z h₁ h₂
    obtain ⟨s⟩ := go x x z hx hx h₁ h₂
    refine ⟨_, _, ?_, s.voyage T hH⟩
    exact ⟨fun t => g ^ s.turn t, fun _ _ => rfl,
      s.success diam b (hx.trans mh) (hx.trans mh) hd⟩
  · intro z h₁ h₂
    obtain ⟨s⟩ := go x y z hx hy h₁ h₂
    refine ⟨_, _, ?_, s.voyage T hH⟩
    exact ⟨fun t => g ^ s.turn t, fun _ _ => rfl,
      s.success diam b (hx.trans mh) (hy.trans mh) hd⟩

namespace Tower

variable {u v : ℂ → ℂ} {D : ι → ℕ} {L η : ℝ}

/-- Air transport between marked points in log coordinates along disk u and disk v. -/
def mat (P : Pattern w) (D : ι → ℕ) (u v : ℂ → ℂ)
    (i : ι) (z : ℂ) : ModeMat (P.block X i) (D i) :=
  exactTransport (T.endpointFamily P (u z) i) (T.endpointFamily P (v z) i) (D i)

lemma analytic (hu : Sail L u) (hv : Sail L v) (i : ι) :
    AnalyticOnNhd ℂ (T.mat P D u v i) (closedBall 0 1) := by
  intro z hz
  have au := hu.analytic z hz
  have av := hv.analytic z hz
  refine analyticAt_l2.mpr fun a b => ?_
  refine (Build.jet_exactTransport (T.endpointFamily P (u z) i) (T.endpointFamily P (v z) i)
    (D i) a b au.cexp av.cexp ?_ ?_).1.congr ?_
  · rw [Function.comp_apply, endpointFamily_z, segment_same, singleton_subset_iff]
    exact exp_mem _
  · rw [Function.comp_apply, endpointFamily_z, segment_same, singleton_subset_iff]
    exact exp_mem _
  · filter_upwards [T.flat (P := P) i au, T.flat (P := P) i av] with z' h₁ h₂
    rw [mat, h₁, h₂]
    rfl

lemma center (h : u 0 = v 0) (i : ι) : T.mat P D u v i 0 = 1 := by
  rw [mat, h, exactTransport_self T.positive]

lemma moderate (sheetTransport : TransportEstimates.{0}) (tune : Tuned w D η H)
    (hu : Sail L u) (hv : Sail L v)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    Moderate w (fun i => T.mat P D u v i (z i)) := by
  have core' (u : ℂ → ℂ) (h : Sail L u) :
      ∀ᶠ i in w.U, Core line (max 1 L) (T.endpointFamily P (u (z i)) i).z :=
    .of_forall fun i => by
      rw [endpointFamily_z]
      exact core (le_max_of_le_right (h.bound _ (by simpa using hz i)))
  exact (tune.trip_bound sheetTransport T.positive (le_max_left ..)
    (core' u hu) (core' v hv)).moderate

lemma drift (H : ℝ) (hu : Sail L u) (p : Circle) :
    ∃ s ∈ 𝓝 p, ∀ z : ι → Circle, (∀ᶠ i in w.U, z i ∈ s) →
      Drift H (cexp (u p)) (T.endpointFamily P (u p)) (fun i => T.endpointFamily P (u (z i)) i) := by
  have cont : ContinuousAt (fun z : Circle => u z) p :=
    (hu.analytic p (by simp)).continuousAt.comp continuous_subtype_val.continuousAt
  refine ⟨{z : Circle | dist (u z) (u p) < 1 / 2 ∧
    dist (cexp (u z)) (cexp (u p)) < exp (-6 * H)}, ?_, fun z hz => ⟨?_, ?_⟩⟩
  · exact (Metric.tendsto_nhds.mp cont _ (by norm_num)).and
      (Metric.tendsto_nhds.mp cont.cexp _ (Real.exp_pos _))
  · exact hz.mono fun i hi => by rw [endpointFamily_z]; exact hi.2.le
  · exact hz.mono fun i hi => by rw [endpointFamily_z]; exact (T.move _ _ _ hi.1).symm

end Tower

theorem HolomorphicGain.of_estimates [Curves.Cover.RET] [CauchyBound]
    (cyl : DiskReturn.CylinderReturns) (sheetTransport : TransportEstimates.{0}) (diskCalibration : DiskCalibration) :
    HolomorphicGain := by
  intro ω hω
  obtain ⟨M, hM, go⟩ := disks cyl ω hω
  refine ⟨M, hM, ?_⟩
  intro H η t k C ζ τ d hH quota hd ι w D _ tune E P B A _ _ _ _ _
    S _ pal tail X _ _ diam small big g f b u v hu hv center
  have : Finite X := Alphabet.finite
  obtain ⟨T⟩ := tower g
  refine ⟨⟨T.mat P D u v, T.analytic hu hv, T.moderate sheetTransport tune hu hv,
    T.center center, ?_⟩⟩
  intro p x y hx hy
  let R := √(Real.log P.k)
  have hd' : d * R + d * R ≤ τ / 2 * R := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hd]) (Real.sqrt_nonneg _)
  have wf := T.markedPair (P := P) hH hM (go _ hH) diam (b p) hd'
    (hu.bound p (by simp)) (hv.bound p (by simp))
  have caps := (b p).caps (u p)
  have bd := wf.bound diskCalibration T.positive S pal tail quota
    (small _ caps) (big _ caps) hx hy
  obtain ⟨s, hs, ds⟩ := T.drift (P := P) H hu p
  obtain ⟨r, hr, dr⟩ := T.drift (P := P) H hv p
  exact ⟨s ∩ r, inter_mem hs hr, bd.mono fun _ h z hz =>
    h tune (ds z (hz.mono fun _ e => e.1)) (dr z (hz.mono fun _ e => e.2))⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Turn
