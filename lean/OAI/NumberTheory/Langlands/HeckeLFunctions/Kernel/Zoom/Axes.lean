module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom.Burst
import OAI.NumberTheory.Langlands.TimeMode.TraceBlock
import OAI.NumberTheory.Langlands.UDual.CasimirCount
import OAI.NumberTheory.Langlands.LieAlg.LieHaar
import OAI.NumberTheory.Langlands.LieAlg.LieProd
import OAI.NumberTheory.Langlands.TimeMode.ModeRapid
import OAI.LieTheory.Langlands.IBP
import OAI.LieTheory.Langlands.Deriv
import OAI.LieTheory.Langlands.Jet
import OAI.NumberTheory.Langlands.CasimirDual
import OAI.NumberTheory.Langlands.TimeGroup.Test

/-!
# Copy estimates

Paper 3 §26
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom

open Analysis.Langlands LieTheory.Langlands

open Nuc TimeGroup _root_.MeasureTheory _root_.Filter _root_.Topology

/-!
We close the abstract single-mode estimates in `Burst`.
The `Transfer` hypothesis (copy comparison as we vary levels)
is already worked out as `TimeMode.traceBlock` bounds, just
identify this with `Kernel.Nuc`'s transform.
`Cube` and `BallRate` are immediate from earlier analysis.
`SpinLaw` is integration by parts: the height is a negative
Laplacian eigenvalue with sign reversed.
-/

section Transfer

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]

variable {f : TimeGroup K → ℂ}

private lemma copy_apply (hf : Test f) (m : TimeMode K) (x) :
    copy f m x = ∫ z, f z • m.act z⁻¹ x ∂kappa K := by
  let L := ContinuousLinearMap.apply ℂ m.Space x
  change L (copy f m) = _
  rw [copy, transform, ← L.integral_comp_comm ((transform_view _).int hf _)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [map_smul]
  congr 1
  change (mode m.1 _).act z⁻¹ x = _
  rw [TimeMode.act_apply, m.act_apply]
  change ((timeChar (-warp (warp.symm m.2)) _) • m.1.act _) x = _
  rw [warp.apply_symm_apply]

private lemma copy_eq (hf : Test f) (m) : copy f m = m.traceBlock f := by
  apply ContinuousLinearMap.ext
  intro x
  rw [copy_apply hf, m.traceBlock_apply (hf.cont.integrable_of_hasCompactSupport hf.supp)]

end Transfer

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]

theorem transfer (q : LieQuotient K) : Transfer q := by
  intro f h
  have hf : Test f := ⟨h.smooth.continuous, h.hasCompactSupport⟩
  have t := test q h
  have ht : Test (lift q f) := ⟨t.continuous, t.hasCompactSupport⟩
  have hi := hf.cont.integrable_of_hasCompactSupport (μ := kappa q.G) hf.supp
  constructor
  · rintro ⟨σ, t⟩ hn
    erw [copy_eq ht]
    exact TimeMode.traceBlock_pull_zero q.proj q.proj_surjective _
      (fun ρ he => hn ⟨⟨ρ, t⟩, Prod.ext he rfl⟩) hi
  · intro m
    rw [copy_eq ht, copy_eq hf]
    exact TimeMode.traceNorm_traceBlock_pull q.proj q.proj_surjective m.1 m.2 hi

variable (G : Type) [Group G] [TopologicalSpace G] [IsCompactLie G]

theorem cube : Cube G := by
  obtain ⟨C, c, h⟩ := UDual.casimir_count G
  exact ⟨C, c.le, fun T hT => h T (le_trans (by norm_num) hT)⟩

variable [MeasurableSpace G] [BorelSpace G]

attribute [local instance 100] LieRing.ofAssociativeRing

theorem ballRate : BallRate G := by
  obtain ⟨C, c, h⟩ := LieAlg.haar_exp_ball_asymptotic (kappa G)
  have e : Module.finrank ℝ (LieAlg (TimeGroup G)) = dim G := by
    rw [(LieAlg.prodEquiv _ _).toLinearEquiv.finrank_eq, Module.finrank_prod,
      LieAlg.equivReal.toLinearEquiv.finrank_eq, Module.finrank_self, add_comm]
    rfl
  simp_rw [e] at h
  have t : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0 : ℝ)) (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) _)).const_mul 2
    filter_upwards [self_mem_nhdsWithin] with ε (e : 0 < ε)
    exact mul_pos (by norm_num) e
  refine ⟨(C+1)*2^dim G, by positivity, ?_⟩
  filter_upwards [t.eventually (h.eventually (ge_mem_nhds (show C < C+1 by linarith))),
    self_mem_nhdsWithin] with ε h (e : 0 < ε)
  rw [mul_assoc, ← mul_pow]
  refine le_trans ?_ ((div_le_iff₀ (by positivity)).mp h)
  have hf : (kappa G) (LieAlg.exp '' Metric.ball 0 (2*ε)) ≠ ⊤ :=
    (measure_mono (Set.image_mono Metric.ball_subset_closedBall)).trans_lt
      (ball_compact _).measure_lt_top |>.ne
  exact measureReal_mono (Set.image_mono (Metric.closedBall_subset_ball (by linarith))) hf

open scoped InnerProductSpace

variable {G} {ι : Type} [Fintype ι]
    (v : ι → LieAlg (TimeGroup G))

private lemma ibp {f g : TimeGroup G → ℂ}
    (hf : IsGroupTest f) (hg : Smooth g) :
    (∫ z, spin v f z * g z ∂kappa G) = ∫ z, f z * spin v g z ∂kappa G := by
  simp only [spin, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simpa [leftItr] using
      (integral_smul_leftItr (μ := kappa G) [v i, v i]
        (hf.smooth.isC _) hf.hasCompactSupport (hg.isC _)).symm
  · intro i _
    exact (hf.smooth.continuous.mul
      ((hg.smooth_leftDeriv _).smooth_leftDeriv _).continuous).integrable_of_hasCompactSupport
        hf.hasCompactSupport.mul_right
  intro i _
  exact (((hf.smooth.smooth_leftDeriv _).smooth_leftDeriv _).continuous.mul
    hg.continuous).integrable_of_hasCompactSupport
      ((hf.hasCompactSupport.leftDeriv _).leftDeriv _).mul_right

variable {m : TimeMode G}

omit [MeasurableSpace G] [BorelSpace G] in
private lemma map_lap (L : m.Space →L[ℝ] ℂ)
    {g : TimeGroup G → m.Space} (hg : Smooth g) (z) :
    spin v (L ∘ g) z = L (leftLap v g z) := by
  have e {g : TimeGroup G → m.Space} (hg : Smooth g) X :
      leftDeriv X (L ∘ g) = L ∘ leftDeriv X g := by
    funext z
    let r x := g (z * LieAlg.exp x)
    change fderiv ℝ (L ∘ r) 0 X = L (fderiv ℝ r 0 X)
    have hr : DifferentiableAt ℝ r 0 :=
      (hg z).differentiable (by simp) 0
    rw [(L.hasFDerivAt.comp 0 hr.hasFDerivAt).fderiv]
    rfl
  rw [spin, Finset.sum_apply, leftLap, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e hg, e (hg.smooth_leftDeriv _)]
  rfl

omit [MeasurableSpace G] [BorelSpace G] in
private lemma test_spin {f : TimeGroup G → ℂ} (hf : IsGroupTest f) :
    Test (spin v f) := by
  unfold spin
  generalize (Finset.univ : Finset ι) = s
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨continuous_const, HasCompactSupport.zero⟩
  | @insert i s hi h =>
    rw [Finset.sum_insert hi]
    exact ⟨(((hf.smooth.smooth_leftDeriv _).smooth_leftDeriv _).continuous.add h.cont),
      ((hf.hasCompactSupport.leftDeriv _).leftDeriv _).add h.supp⟩

private lemma rate {f : TimeGroup G → ℂ} (hf : Test f) (x y : m.Space) :
    ⟪y, copy f m x⟫_ℂ = ∫ z, f z * ⟪m.act z y, x⟫_ℂ ∂kappa G := by
  change (innerSL ℂ y) _ = _
  rw [copy_apply hf, ← ContinuousLinearMap.integral_comp_comm]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [map_smul]
    exact congrArg _ (m.urep.inner_act z y x).symm
  exact (hf.cont.smul
    ((m.urep.continuous_act _).comp continuous_inv)).integrable_of_hasCompactSupport
      hf.supp.smul_right

private lemma rate_spin
    (hs : ∀ y, Smooth (fun z => m.act z y))
    (he : ∀ y z, leftLap v (fun z => m.act z y) z = (-height m) • m.act z y)
    {f : TimeGroup G → ℂ} (hf : IsGroupTest f) :
    copy (spin v f) m = -(height m • copy f m) := by
  have t : Test f := ⟨hf.smooth.continuous, hf.hasCompactSupport⟩
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  let L : m.Space →L[ℝ] ℂ :=
    { toFun := fun y => ⟪y, x⟫_ℂ
      map_add' := fun y z => inner_add_left ..
      map_smul' := fun a y => inner_smul_real_left ..
      cont := continuous_id.inner continuous_const }
  have r z : ⟪y, (-height m) • z⟫_ℂ = (-height m) • ⟪y, z⟫_ℂ :=
    map_smul ((innerSL ℂ y).restrictScalars ℝ) _ _
  rw [rate (test_spin _ hf), neg_apply, smul_apply, ← neg_smul, r, rate t]
  have s : Smooth (L ∘ fun z => m.act z y) :=
    fun z => L.contDiff.comp (hs y z)
  refine (ibp v hf s).trans ?_
  rw [← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [map_lap _ _ (hs y), he, map_smul, mul_smul_comm]
  rfl

variable (G) in
theorem spinLaw : SpinLaw G := by
  obtain ⟨ι, fin, v, h⟩ := TimeMode.exists_axes G
  refine ⟨ι, fin, v, fun f t m => rate_spin v (fun y => (h m y).1) ?_ t⟩
  intro y z
  rw [leftLap, (h m y).2 z, height, add_comm, neg_smul, neg_smul,
    Complex.coe_smul]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom
