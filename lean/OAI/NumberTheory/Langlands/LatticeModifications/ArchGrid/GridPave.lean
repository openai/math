module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.ArchGridAsymptotic
public import OAI.NumberTheory.Langlands.CubeChart.Coupled.Coupling
import OAI.NumberTheory.Langlands.CubeChart.CubeCover

/-!
# Lower tiling in a different frame

Pack small translates of the physical-coordinate cube into a cube in
the exterior coordinates. Place the strip grid inside each translate.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid

open Filter Topology Real

noncomputable section

variable (q : Gears) (x : Chip) (m : Micro)

private def width := span m / scale q x m

private def moat := sep m / scale q x m

variable {H : Type} [Group H]

private lemma pack_low {δ ℓ : ℝ} {C D : CubeChart H q.g}
    (o : LowTile q x m ℓ → H)
    (mem : ∀ j g, g ∈ D.cube (width q x m) → o j * g ∈ C.cube ℓ)
    (far : ∀ j k, j ≠ k → ∀ g ∈ D.cube (width q x m), ∀ h ∈ D.cube (width q x m),
      moat q x m ≤ ‖D.coord (o j * g) - D.coord (o k * h)‖)
    (ex : ∀ u, ‖u‖ ≤ width q x m / 2 → D.coord (D.atPt u) = u)
    (small : width q x m ≤ spot m) (hp : 0 < δ) (big : 2*δ ≤ span m) :
    LowOK q x m ℓ δ C D (sample q x m ℓ δ C D) := by
  suffices h : ∃ s, LowOK q x m ℓ δ C D s by
    rw [sample,dite_eq_left h]
    exact h.choose_spec
  have hi : ((count m δ : ℝ) - 1)*δ ≤ span m := by
    rw [count,Nat.cast_add,Nat.cast_one,add_sub_cancel_right, ← le_div_iff₀ hp]
    exact Nat.floor_le (by positivity)
  let z (i : ListIdx q x m ℓ δ) := fun j => δ*centered (i.2 j) / scale q x m
  have hq := scale_pos q x m
  have hz i : ‖z i‖ ≤ width q x m / 2 := by
    rw [width,div_right_comm,pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    unfold z
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hq]
    exact div_le_div_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_left (abs_centered (i.2 j)) hp.le]) hq.le
  have hm i := D.mem_cube (hz i)
  refine ⟨fun i => o i.1 * D.atPt (z i),
    fun i => mem _ _ (hm i),?_, ⟨fun j => (o j)⁻¹,?_⟩,?_,hi⟩
  · intro i j h
    rw [norm_coord_sub, ← div_le_iff₀' hq]
    exact far _ _ h _ (hm i) _ (hm j)
  · intro i
    rw [inv_mul_cancel_left]
    refine ⟨D.cube_mono small (hm i),?_⟩
    rw [coord,ex _ (hz i)]
    funext j
    exact mul_div_cancel₀ _ hq.ne'
  · have h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (span m / δ))
    rw [count,Nat.cast_add,Nat.cast_one]
    linarith

section
variable {I : Type*} {U : UFrame I} {μ : I → Micro} {ℓ : I → ℝ} (hm : BigMicro U μ)
  (hw : ∀ᶠ i in U.f, Wide x (μ i) (ℓ i))

include hm hw

private lemma trim :
    Tendsto (fun i => ℓ i / slack (μ i) (ℓ i)) U.f (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (slack_small hm x hw)
  · filter_upwards [hw] with i hi
    have := hi.pos
    unfold slack
    positivity
  · filter_upwards [hw] with i hi
    have := hi.pos
    rw [slack,div_le_iff₀ (by positivity)]
    nth_rw 1 [← sq_sqrt hi.pos.le]
    rw [sq]
    gcongr <;> exact le_add_of_nonneg_right (by positivity)

private lemma width_gap :
    Tendsto (fun i => width q x (μ i) / ℓ i / slack (μ i) (ℓ i)) U.f (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε hp => ?_)
  simp only [dist_zero_right,Real.norm_eq_abs]
  growth unfold [width,scale,span,slack] [hm.scale,hm.gain,hm.scan q x,margins hm x hw,hp]

private lemma moat_gap :
    Tendsto (fun i => moat q x (μ i) / width q x (μ i) / slack (μ i) (ℓ i)) U.f (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε hp => ?_)
  simp only [dist_zero_right,Real.norm_eq_abs]
  growth unfold [moat,width,scale,sep,span,slack]
    [hm.scale,hm.gain,hm.scan q x,margins hm x hw,hp]

public theorem low_eventually [TopologicalSpace H] [IsTopologicalGroup H]
    {C D : CubeChart H q.g} (h : C.Coupled D) {δ : ℝ} (hp : 0 < δ) :
    ∀ᶠ i in U.f, LowOK q x (μ i) (ℓ i) δ C D (sample q x (μ i) (ℓ i) δ C D) := by
  have pos := hw.mono fun i hi => And.intro hi.pos
    (And.intro (show 0 < width q x (μ i) from div_pos (span_pos _) (scale_pos ..))
      (show 0 < slack (μ i) (ℓ i) from by have := hi.pos; unfold slack; positivity))
  have pave := CubeChart.pave_pack h.exterior h.interior h.shape ℓ _ _ _ pos
    (slack_small hm x hw) (trim x hm hw) (width_gap q x hm hw) (moat_gap q x hm hw)
  obtain ⟨a,ha,e⟩ := Metric.eventually_nhds_iff.mp h.interior.exact
  have t := (narrow_small hm (.of_forall fun i => spot_side (μ i))).mono_right nhdsWithin_le_nhds
  have small : ∀ᶠ i in U.f, width q x (μ i) ≤ spot (μ i) := by
    growth unfold [width,scale,span,spot] [hm.scale,hm.gain,hm.scan q x]
  have big : ∀ᶠ i in U.f, 2*δ ≤ span (μ i) := by
    growth unfold [span] [hm.scale,hp]
  filter_upwards [pave,t.eventually (gt_mem_nhds ha),small,big] with i p t s b
  obtain ⟨o,mem,far⟩ := p
  refine pack_low q x _ o mem far (fun u hu => e ?_) s hp b
  rw [dist_zero_right]
  linarith

end
end
end OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
