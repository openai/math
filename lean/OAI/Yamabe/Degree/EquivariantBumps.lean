module

public import OAI.Yamabe.Degree.CokernelSpanning
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.Yamabe.Gauge.Slice
import OAI.Yamabe.Gauge.OrbitSpace

namespace OAI

/-!
# Equivariant bumps

Average-free construction in the presence of a slice: pull an ordinary bump
back through the slice projection to a gauge-fixed affine plane. To check
support after extension by zero, use quotient regularity.

A slice gauge also produces, from a missing direction in the target, a
global smooth equivariant perturbation realizing that value, with compact
derivative under the target representation hypothesis.
-/

set_option autoImplicit false

noncomputable section

open Function Set Filter
open scoped Topology ContDiff

namespace Yamabe.Degree
open Yamabe.Gauge Yamabe.Manifolds

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {a : AffineAction G X} {b : SmoothRepresentation G Y}

namespace Transversality

omit [CompleteSpace X] in
private theorem smooth_proj {x : X} {B : X →L[ℝ] Lie G} (s : a.Slice x B)
    {y : X} (hy : y ∈ s.U) : ContDiffAt ℝ ∞ s.proj y :=
  (s.smoothOn_proj.smoothAt (s.isOpen.mem_nhds hy)).contDiffAt

omit [CompleteSpace X] in
public theorem exists_bump (ha : a.Regular) {x : X} (hx : a.Free x)
    {U : Set X} (hU : U ∈ 𝓝 x) (stable : a.Stable U) :
    ∃ φ : X → ℝ, ContDiff ℝ ∞ φ ∧ (∀ g y, φ (a.act g y) = φ y) ∧
      φ =ᶠ[𝓝 x] (fun _ => 1) ∧ (∀ y, 0 ≤ φ y) ∧ tsupport φ ⊆ U := by
  have := ha.metrizableSpace
  obtain ⟨B, ⟨s⟩⟩ := ha.has_slice hx
  -- A closed quotient neighborhood within the slice and desired support.
  have hq : a.orbitProjection '' (U ∩ s.U) ∈ 𝓝 (a.orbitProjection x) :=
    a.isOpenMap_q.image_mem_nhds (inter_mem hU (s.isOpen.mem_nhds s.mem))
  obtain ⟨W, n, cl, sub⟩ := exists_mem_nhds_isClosed_subset hq
  have small : a.orbitProjection ⁻¹' W ⊆ U ∩ s.U := by
    intro y hy
    obtain ⟨z, hz, e⟩ := sub hy
    obtain ⟨g, rfl⟩ := a.q_eq_q.mp e
    exact ⟨stable g hz.1, s.stable g hz.2⟩
  -- Center an ordinary bump. Pull it back from the slice by projection.
  have t : Tendsto (fun v => v + x) (𝓝 0) (𝓝 x) := by
    simpa using! (continuous_id.add (continuous_const (y := x))).tendsto (0 : X)
  obtain ⟨f, smooth, one, ts⟩ := ha.has_bumps _ (t ((a.continuous_q.tendsto x) n))
  let φ := fun y => f (s.proj y - x) ^ 2
  have sup : tsupport φ ⊆ U ∩ s.U := by
    refine Subset.trans (closure_minimal ?_ (cl.preimage a.continuous_q)) small
    intro y hy
    have ne : f (s.proj y - x) ≠ 0 := by
      intro h; exact hy (by simp [φ, h])
    have hw : a.orbitProjection (s.proj y - x + x) ∈ W := ts (subset_tsupport f ne)
    simpa [AffineAction.Slice.proj] using hw
  have off y (hy : y ∉ s.U) : φ =ᶠ[𝓝 y] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => hy (sup h).2
  refine ⟨φ, ?_, ?_, ?_, fun _ => sq_nonneg _, sup.trans inter_subset_left⟩
  · refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ s.U
    · exact ((smooth_iff.mp smooth).comp_contDiffAt y
        ((smooth_proj s hy).sub contDiffAt_const)).pow _
    · exact contDiffAt_const.congr_of_eventuallyEq (off y hy)
  · intro g y
    by_cases hy : y ∈ s.U
    · simp [φ, s.proj_act g hy]
    · have hy' : a.act g y ∉ s.U := by
        intro h; apply hy; simpa using s.stable g⁻¹ h
      exact (off _ hy').self_of_nhds.trans (off _ hy).self_of_nhds.symm
  · have lim : Tendsto (fun y => s.proj y - x) (𝓝 x) (𝓝 0) := by
      simpa [ContinuousAt, s.proj_self] using! (smooth_proj s s.mem).continuousAt.sub
        (tendsto_const_nhds (x := x))
    filter_upwards [lim.eventually one] with y hy
    simp [φ, hy]

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem orbital (b : SmoothRepresentation G Y) (y : Y)
    {x : X} {B : X →L[ℝ] Lie G} (s : a.Slice x B)
    {z : X} (hz : z ∈ s.U) :
    let f := fun z => b.lin (s.gauge z) y
    ContDiffAt ℝ ∞ f z ∧ (b.CompactDerivative → IsCompactOperator (fderiv ℝ f z)) := by
  intro f
  have sm := s.smooth.smoothAt (s.isOpen.mem_nhds hz)
  constructor
  · exact (b.smooth_lin_apply.comp_smoothAt (sm.prodMk smoothAt_const)).contDiffAt
  intro hb
  -- Normalize gauge at z to factor derivative through the infinitesimal action.
  let g w := s.gauge w * (s.gauge z)⁻¹
  let l w := Lie.log G (g w)
  have sg : SmoothAt ⊤ g z := sm.gmul smoothAt_const
  have gz : g z = 1 := by simp [g]
  have lz : l z = 0 := by simp [l, gz]
  have dl : DifferentiableAt ℝ l z :=
    ((Lie.smoothAt_log G).comp_of_eq sg gz).contDiffAt.differentiableAt (by simp)
  have df : HasFDerivAt f (b.d (f z) ∘L fderiv ℝ l z) z := by
    have d := b.hasFDerivAt_d (f z)
    rw [← lz] at d
    apply (d.comp z dl.hasFDerivAt).congr_of_eventuallyEq
    have tend : Tendsto g (𝓝 z) (𝓝 1) := gz ▸ sg.continuousAt
    filter_upwards [tend.eventually (Lie.exp_log_ee G)] with w hw
    change Lie.exp G (l w) = g w at hw
    change b.lin (s.gauge w) y = b.lin (Lie.exp G (l w)) (f z)
    rw [hw, show s.gauge w = g w * s.gauge z by simp [g], map_mul]; rfl
  rw [df.fderiv]
  exact (hb _).comp_clm _

omit [CompleteSpace Y] [CompleteSpace X] in
public theorem exists_column (ha : a.Regular) (b : SmoothRepresentation G Y)
    {x : X} (hx : a.Free x) (y : Y) :
    ∃ ψ : X → Y, ContDiff ℝ ∞ ψ ∧ Equivariant a b ψ ∧ ψ x = y ∧
      (b.CompactDerivative → ∀ z, IsCompactOperator (fderiv ℝ ψ z)) := by
  obtain ⟨B, ⟨s⟩⟩ := ha.has_slice hx
  obtain ⟨φ, sm, inv, one, -, sup⟩ := exists_bump ha hx (s.isOpen.mem_nhds s.mem) s.stable
  let f z := b.lin (s.gauge z) y
  let ψ z := φ z • f z
  have offφ z (hz : z ∉ s.U) : φ =ᶠ[𝓝 z] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => hz (sup h)
  have off z (hz : z ∉ s.U) : ψ =ᶠ[𝓝 z] 0 := by
    filter_upwards [offφ z hz] with z hz; simp [ψ, hz]
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ s.U
    · exact sm.contDiffAt.smul (orbital b y s hz).1
    · exact contDiffAt_const.congr_of_eventuallyEq (off z hz)
  · intro g z
    dsimp only [ψ, f]
    rw [inv, map_smul]
    by_cases hz : z ∈ s.U
    · rw [s.gauge_act g hz, map_mul]; rfl
    · simp [(offφ z hz).self_of_nhds]
  · rw [show ψ x = φ x • b.lin (s.gauge x) y from rfl, s.gauge_self, map_one,
      show φ x = 1 from one.self_of_nhds, one_smul]; rfl
  · intro hb z
    by_cases hz : z ∈ s.U
    · have h : ContDiffAt ℝ ∞ f z := (orbital b y s hz).1
      have d := (sm.differentiable (by simp) z).hasFDerivAt.smul
        (h.differentiableAt (by simp)).hasFDerivAt
      change HasFDerivAt ψ _ z at d
      rw [d.fderiv]
      exact ((orbital b y s hz).2 hb).smul (φ z) |>.add
        (((isCompactOperator_id (E := ℝ)).comp_clm (fderiv ℝ φ z)).clm_comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (f z)))
    · rw [(off z hz).fderiv_eq]
      simp; exact isCompactOperator_zero

end Transversality

end Yamabe.Degree

end

end OAI
