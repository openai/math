module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeHoles
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PlaneCharts
import Mathlib.Algebra.Module.Torsion.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomains
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Lattice
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PuncturedLines
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.DirichletProblem
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PoissonExtension
import OAI.NumberTheory.Transcendence.Schanuel.DiskExit.Approximation

/-!
# Geometry and the unbounded exit disk

* Geometry of holes, decoding a knot index
* LatticeExitEstimate: a single disk (unbounded allowed), exits to lattice
  knots a.e. on the circle. Used for literal "almost all" hedge
  in *Arithmetic estimates* §F6.

LatticeExitEstimate: the square moment is bounded directly along interior
circles by the theta correction from Schanuel.DiskExit. With this
bound, the covering disk, though possibly unbounded, has radial
values a.e. and controlled square moment up to the boundary.
-/

@[expose] public section
noncomputable section

open Set Metric Filter MeasureTheory Real
open scoped Topology UpperHalfPlane

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.NumberTheory.Transcendence.Schanuel

/-! ## Boundaries avoiding holes -/

variable {Ω : Set ℂ} {r : ℝ}

/-- Staying behind an outer rim avoiding all lattice holes.
Such a rim even forces disjointness of holes (unless there are
no holes inside). -/
structure LatticeComplement (Ω : Set ℂ) (L : Basis) (u : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  op : IsOpen Ω
  bd : Bornology.IsBounded Ω
  avoids : ∀ z ∈ frontier Ω, ∀ n, r < dist z (u + L (inc n))

namespace LatticeComplement

variable {L : Basis} {u : ℂ}

local notation "p" => (fun n => u + L (inc n))

lemma finite (h : LatticeComplement Ω L u r) : (p ⁻¹' closure Ω).Finite :=
  ((closed_grid L u).isCompact_preimage h.bd.isCompact_closure).finite_of_discrete

lemma inside (h : LatticeComplement Ω L u r) {n} {z}
    (hz : z ∈ closure Ω) (d : dist z (p n) ≤ r) :
    closedBall (p n) r ⊆ Ω := by
  have dis : Disjoint (frontier Ω) (closedBall (p n) r) := disjoint_left.mpr
    (fun _ w => (h.avoids _ w n).not_ge)
  have m : z ∈ Ω := by
    by_contra k
    exact disjoint_left.mp dis ⟨hz, fun i => k (interior_subset i)⟩ d
  have := isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (p n) r).isPreconnected
  have e := (isClopen_preimage_val h.op dis).eq_univ ⟨⟨z,d⟩,m⟩
  exact fun w dw => (Set.ext_iff.mp e ⟨w,dw⟩).mpr trivial

lemma inner (h : LatticeComplement Ω L u r) {n} {z}
    (hz : z ∈ closure Ω) (d : dist z (p n) ≤ r) : p n ∈ Ω :=
  h.inside hz d (mem_closedBall_self h.pos.le)

lemma gap (h : LatticeComplement Ω L u r) {m n} (mm : p m ∈ Ω) (hne : m ≠ n) :
    2*r < dist (p m) (p n) := by
  by_contra! d
  apply (infinite_range_add_nsmul_iff m (n-m)).mpr (sub_ne_zero.mpr (Ne.symm hne))
  refine h.finite.subset (range_subset_iff.mpr ?_)
  intro k
  change p (m + k • (n-m)) ∈ closure Ω
  induction k with
  | zero => simpa using subset_closure mm
  | succ k ih =>
    rw [succ_nsmul, ← add_assoc]
    generalize m + k • (n-m) = l at *
    have sm : dist (p l) (p (l + (n-m))) ≤ r+r := by
      simpa [inc_add, inc_sub, dist_eq_norm, two_mul] using d
    obtain ⟨z,a,b⟩ := not_disjoint_iff.mp
      ((disjoint_closedBall_closedBall_iff h.pos.le h.pos.le).not.mpr sm.not_gt)
    exact subset_closure (h.inner (subset_closure
      (h.inside ih (mem_closedBall_self h.pos.le) a)) b)

lemma unique (h : LatticeComplement Ω L u r) {m n} {z}
    (hz : z ∈ closure Ω) (d : dist z (p m) ≤ r) (d' : dist z (p n) ≤ r) : m = n := by
  by_contra ne
  linarith only [h.gap (h.inner hz d) ne, dist_triangle_left (p m) (p n) z, d, d']

lemma connected [Archipelago] (h : LatticeComplement Ω L u r) (hc : IsConnected Ω) :
    IsConnected (perforate Ω p r) := by
  constructor
  · have ne : Ω ≠ univ := by
      rintro rfl
      have c := h.bd.isCompact_closure
      rw [closure_univ] at c
      exact NoncompactSpace.noncompact_univ c
    obtain ⟨z,hz⟩ := nonempty_frontier_iff.mpr ⟨hc.1, ne⟩
    obtain ⟨w,hw,ww⟩ := mem_closure_iff_nhds.mp hz.1 _
      ((holes_open isOpen_univ (closed_grid L u).isClosed_range (r := r)).mem_nhds
        ⟨trivial, by rintro _ ⟨n,rfl⟩; exact h.avoids z hz n⟩)
    exact ⟨w,ww, fun n => hw.2 _ (mem_range_self n)⟩
  · let P := p '' (p ⁻¹' closure Ω)
    rw [show perforate Ω p r = {z ∈ Ω | ∀ v ∈ P, r < dist z v} by
      ext z
      simp only [perforate, P, mem_ofPred_eq, forall_mem_image, and_congr_right_iff]
      exact fun hz => ⟨fun w n _ => w n, fun w n => lt_of_not_ge fun d =>
        (@w n (subset_closure <| h.inner (subset_closure hz) d)).not_ge d⟩]
    apply Archipelago.connected h.op hc.2 (h.finite.image _) h.pos
    · rintro _ ⟨n, m, rfl⟩
      exact h.inside m (mem_closedBall_self h.pos.le)
    · rintro _ ⟨n,m,rfl⟩ _ ⟨l,-,rfl⟩ ne
      exact h.gap (h.inner m (mem_closedBall_self h.pos.le)) (ne ∘ congrArg p)

end LatticeComplement

/-! ## PhaseTest geometry -/

variable {τ : ℍ} {β : Plane ℝ} {k : ℝ}

lemma knotPoint_eq (τ : ℍ) (β : Plane ℝ) :
    knotPoint τ β = fun n => Z τ β + basis τ (inc n) := by
  funext n
  exact (Z_add ..).trans (add_comm ..)

lemma knot_closed (τ : ℍ) (β : Plane ℝ) : IsClosed (range (knotPoint τ β)) := by
  rw [knotPoint_eq]; exact (closed_grid ..).isClosed_range

lemma sound_open (h : IsOpen Ω) : IsOpen (sound τ β k Ω) := by
  rw [sound, perforate_eq]
  exact holes_open h (knot_closed τ β)

lemma sound_sub : sound τ β k Ω ⊆ Ω := fun _ m => m.1

lemma has_knot {z} (h : z ∈ Ω) (bad : z ∉ sound τ β k Ω) :
    ∃ n, dist z (knotPoint τ β n) ≤ holeRadius 2 k := by
  by_contra! no
  exact bad ⟨h,no⟩

lemma decode (op : IsOpen Ω) {b : Circle → ℂ}
    (m : AEMeasurable b OAI.Analysis.Harmonic.circleMeasure)
    (sup : ∀ᵐ ζ ∂OAI.Analysis.Harmonic.circleMeasure, b ζ ∈ closure Ω \ sound τ β k Ω) :
    ∃ (l : Circle → ℂ) (j : Circle → Plane ℤ), l =ᵐ[OAI.Analysis.Harmonic.circleMeasure] b ∧
      Measurable l ∧ Measurable j ∧ ∀ ζ, l ζ ∈ closure Ω ∧
        (l ζ ∈ Ω → dist (l ζ) (knotPoint τ β (j ζ)) ≤ holeRadius 2 k) := by
  classical
  let D := closure Ω \ sound τ β k Ω
  obtain ⟨ζ₀, μ⟩ := sup.exists
  let l ζ := if m.mk b ζ ∈ D then m.mk b ζ else b ζ₀
  have lm : Measurable l := m.measurable_mk.ite
    (m.measurable_mk (isClosed_closure.sdiff (sound_open op)).measurableSet) measurable_const
  have ll ζ : l ζ ∈ D := by unfold l; split <;> assumption
  obtain ⟨p, surj⟩ := exists_surjective_nat (Plane ℤ)
  have h ζ : ∃ n : ℕ, l ζ ∈ Ω → dist (l ζ) (knotPoint τ β (p n)) ≤ holeRadius 2 k := by
    by_cases hz : l ζ ∈ Ω
    · obtain ⟨n,d⟩ := has_knot hz (ll ζ).2
      obtain ⟨i,rfl⟩ := surj n
      exact ⟨i, fun _ => d⟩
    · exact ⟨0, fun m => (hz m).elim⟩
  refine ⟨l, fun ζ => p (Nat.find (h ζ)), ?_, lm,
    (measurable_of_countable p).comp (measurable_find h ?_), fun ζ =>
      ⟨(ll ζ).1, Nat.find_spec (h ζ)⟩⟩
  · filter_upwards [sup,m.ae_eq_mk] with ζ s e
    exact (ite_eq_left (e ▸ s)).trans e.symm
  · intro n
    simp only [imp_iff_not_or]
    exact (lm op.measurableSet).compl.union
      (measurableSet_le (lm.dist measurable_const) measurable_const)

lemma knot_norm {D : ℝ} (hk : 1 ≤ k)
    (h : ‖(basis τ).symm.toContinuousLinearMap‖ ≤ D)
    {z n} (d : dist z (knotPoint τ β n) ≤ holeRadius 2 k) :
    ‖inc n‖ ≤ D * (‖z‖ + 1) + ‖β‖ := by
  have k1 : holeRadius 2 k ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have s : ‖knotPoint τ β n‖ ≤ ‖z‖ + 1 := by
    linarith only [d,k1,norm_sub_norm_le (knotPoint τ β n) z,
      dist_comm z (knotPoint τ β n), dist_eq_norm (knotPoint τ β n) z]
  refine le_trans (show ‖inc n‖ ≤ ‖inc n + β‖ + ‖β‖ by
    simpa using norm_sub_le (inc n + β) β) (add_le_add_left ?_ _)
  rw [← (basis τ).symm_apply_apply (inc n + β)]
  exact ((basis τ).symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul h s (norm_nonneg _) ((norm_nonneg _).trans h))

/-! ## LatticeExitEstimate -/

local notation "𝔻" => ball (0:ℂ) 1
local notation "𝕚" => UpperHalfPlane.I
local notation "ocean" k:max => sound 𝕚 0 k univ
local notation "m" => OAI.Analysis.Harmonic.circleMeasure

private lemma castaway [SurfaceMetric.Plank] (pot : Schanuel.EllipticTwist.Potential) :
    ∃ C > (0:ℝ), ∀ k : ℝ, 1 ≤ k → ∀ x : ℂ,
    ∃ (f : ℂ → ℂ) (b : Circle → ℂ),
      DifferentiableOn ℂ f 𝔻 ∧ f 0 = x ∧ (∀ᵐ ζ ∂m, Radial f ζ (b ζ)) ∧
      (∀ᵐ ζ ∂m, b ζ ∉ ocean k) ∧
      Integrable (fun ζ => dist (b ζ) x ^ 2) m ∧ (∫ ζ, dist (b ζ) x ^ 2 ∂m) ≤ C * k ∧
      ∀ r ∈ Ioo (0:ℝ) 1, (∫ ζ : Circle, dist (f (r * (ζ:ℂ))) x ^ 2 ∂m) ≤ C * k := by
  obtain ⟨C, cp, h⟩ := pot
  obtain ⟨F,d,Fval⟩ := h 𝕚 (by norm_num)
  refine ⟨2 * (4/π) * (C+2), by positivity, fun k hk x => ?_⟩
  by_cases miss : x ∉ ocean k
  · refine ⟨fun _ => x, fun _ => x, differentiableOn_const _, rfl,
      .of_forall fun _ => tendsto_const_nhds, .of_forall fun _ => miss,
      integrable_const _, ?_, fun _ _ => ?_⟩ <;> simp <;> positivity
  have op : IsOpen (ocean k) := sound_open isOpen_univ
  have nin : (ocean k)ᶜ.Nontrivial := by
    apply (infinite_of_mem_nhds (knotPoint 𝕚 0 0) _).nontrivial
    exact mem_of_superset (closedBall_mem_nhds _ (hole_pos 2 k))
      (fun _ hw h => (h.2 0).not_ge hw)
  obtain ⟨f,cen,hol,maps,cov⟩ := SurfaceMetric.Plank.uniform op nin x (not_not.mp miss)
  have chart : ChartDisk (ocean k) x f := ⟨cen,hol,maps,cov⟩
  have bound (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      (∫ ζ, ‖f (r * ((ζ:Circle):ℂ))-x‖^2 ∂m) ≤ 4/π * (C + |log (holeRadius 2 k)|) := by
    have fa : AnalyticOnNhd ℂ (fun z => f (r*z)) (closedBall 0 1) := fun z hz =>
      (hol.analyticOnNhd isOpen_ball _ (rings hr hz)).comp (by fun_prop)
    have g z (hz : z ∈ closedBall (0:ℂ) 1) := Fval (f (r*z)) _ (hole_pos 2 k)
      (fun n => by
        rw [show Schanuel.EllipticTwist.lat 𝕚 n = knotPoint 𝕚 0 (fun i => if i then n 0 else n 1) by
          simp [Schanuel.EllipticTwist.lat, Schanuel.EllipticTwist.arg, Schanuel.EllipticTwist.inc, knotPoint, Z, inc]; ring]
        exact ((maps (rings hr hz)).2 _).le)
    simpa [OAI.Analysis.Harmonic.avg_eq_integral_one] using DiskExit.secondMoment (𝕚).im_pos fa
      (show _ = x by simpa) d g
  obtain ⟨a,ai,ab,tr⟩ := fatou (hol.sub_const x) bound
  have tr' : ∀ᵐ ζ ∂m, Radial f ζ (a ζ + x) := by
    filter_upwards [tr] with ζ h
    unfold Radial at *
    simpa using h.add_const x
  have upper : 2 * (4/π * (C + |log (holeRadius 2 k)|)) ≤ 2*(4/π)*(C+2)*k := by
    rw [holeRadius,log_exp,abs_of_neg (by linarith only [hk]),← mul_assoc,
      mul_assoc (2*(4/π)) (C+2)]
    gcongr
    nlinarith only [hk,cp]
  refine ⟨f,fun ζ => a ζ + x,hol,cen,tr',?_,by simpa,?_,?_⟩
  · filter_upwards [tr'] with ζ h
    rw [← op.interior_eq]
    exact (chart.shore op h).2
  · simpa using ab.trans upper
  · intro r hr
    simp only [dist_eq_norm]
    exact (bound r hr).trans ((le_mul_of_one_le_left (by positivity) (by norm_num)).trans upper)

private lemma dues {k C B : ℝ} {x : ℂ} (hk : 1 ≤ k) (hx : ‖x‖ ≤ B * √k)
    {l : Circle → ℂ} (i' : Integrable (fun ζ => dist (l ζ) x ^ 2) m)
    (d' : (∫ ζ, dist (l ζ) x ^ 2 ∂m) ≤ C * k)
    (g : Circle → ℝ) (mg : Measurable g) (pg : ∀ ζ, 0 ≤ g ζ)
    (n : ∀ ζ, g ζ ≤ ‖l ζ‖ + 1) :
    Integrable (fun ζ => g ζ ^ 2) m ∧ (∫ ζ, g ζ ^ 2 ∂m) ≤ 2*(C + (B+1)^2)*k := by
  have jp ζ : g ζ^2 ≤ 2 * (dist (l ζ) x ^ 2 + (B+1)^2*k) := by
    have kp : 1 ≤ √k := one_le_sqrt.mpr hk
    have v : g ζ ≤ dist (l ζ) x + (B+1)*√k := by
      rw [dist_eq_norm]
      linarith only [kp,n ζ,hx,norm_sub_norm_le (l ζ) x]
    simpa only [mul_pow, sq_sqrt (show 0 ≤ k by positivity)] using
      (pow_le_pow_left₀ (pg ζ) v 2).trans add_sq_le
  have bi := (i'.add (integrable_const ((B+1)^2*k))).const_mul 2
  have ji : Integrable (fun ζ => g ζ^2) m := bi.mono'
    ((mg.pow_const 2).aestronglyMeasurable)
    (.of_forall fun ζ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact jp ζ)
  refine ⟨ji, (integral_mono ji bi jp).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add i' (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul]
  linarith only [d']

theorem adrift_inner [SurfaceMetric.Plank] (pot : Schanuel.EllipticTwist.Potential) (B : ℝ) :
    ∃ C : ℝ, ∀ k : ℝ, 1 ≤ k → ∀ x : ℂ, ‖x‖ ≤ B * Real.sqrt k →
      ∃ (f : ℂ → ℂ) (b : Circle → ℂ) (j : Circle → Plane ℤ),
        DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = x ∧ (∀ᵐ ζ ∂m, Radial f ζ (b ζ)) ∧
        Measurable j ∧ (∀ ζ, dist (b ζ) (knotPoint UpperHalfPlane.I 0 (j ζ)) ≤ holeRadius 2 k) ∧
        Integrable (fun ζ => ‖inc (j ζ)‖^2) m ∧ (∫ ζ, ‖inc (j ζ)‖^2 ∂m) ≤ C * k ∧
        Integrable (fun ζ => dist (b ζ) x ^ 2) m ∧ (∫ ζ, dist (b ζ) x ^ 2 ∂m) ≤ C * k ∧
        ∀ r ∈ Ioo (0:ℝ) 1, (∫ ζ : Circle, ‖f (r * (ζ:ℂ))‖ ^ 2 ∂m) ≤ C * k := by
  obtain ⟨C,cp,h⟩ := castaway pot
  refine ⟨2*(C + (B+1)^2), fun k hk x hx => ?_⟩
  obtain ⟨f,b,hol,cen,tr,sup,i,d,inner⟩ := h k hk x
  obtain ⟨l,j,e,-,jm,near⟩ := decode isOpen_univ
    (radial_meas hol.continuousOn tr).aemeasurable
    (sup.mono fun _ h => ⟨subset_closure trivial,h⟩)
  have lnear ζ := (near ζ).2 trivial
  have ll : (fun ζ => dist (l ζ) x ^ 2) =ᵐ[m] fun ζ => dist (b ζ) x ^ 2 := by
    filter_upwards [e] with ζ h; rw [h]
  have i' := i.congr ll.symm
  have d' := (integral_congr_ae ll).trans_le d
  have jd := dues hk hx i' d' (fun ζ => ‖inc (j ζ)‖)
    ((measurable_of_countable (fun n => ‖inc n‖)).comp jm) (fun _ => norm_nonneg _)
    (fun ζ => by simpa using knot_norm hk basis_I (lnear ζ))
  refine ⟨f,l,j,hol,cen, ?_, jm, lnear, jd.1, jd.2, i', d'.trans ?_, ?_⟩
  · filter_upwards [e,tr] with ζ eq rad
    rwa [eq]
  · gcongr
    linarith only [cp,sq_nonneg (B+1)]
  · intro r hr
    have c := on_ring hol.continuousOn hr
    exact (dues hk hx (ci ((c.dist continuous_const).pow _)) (inner r hr)
      _ c.norm.measurable (fun _ => norm_nonneg _)
      (fun _ => le_add_of_nonneg_right zero_le_one)).2

theorem latticeExitEstimate_holds [SurfaceMetric.Plank] (pot : Schanuel.EllipticTwist.Potential) : LatticeExitEstimate where
  ae_disk B := by
    obtain ⟨C,h⟩ := adrift_inner pot B
    refine ⟨C,fun k hk x hx => ?_⟩
    obtain ⟨f,l,j,u,v,w,e,n,i,d,p,q,-⟩ := h k hk x hx
    exact ⟨f,l,j,u,v,w,e,n,i,d,p,q⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
