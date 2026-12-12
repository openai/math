module

public import OAI.Yamabe.LowerBound.Corner.Annulus
public import OAI.Yamabe.LowerBound.SurgeryCharts
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Surgery.TorusSurgery.OperationConnected
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
Construct the surgery chart and collapsing cometric at the exceptional corner.
-/

namespace OAI

noncomputable section
namespace Yamabe.LowerBound.Corner

open Filter Set Topology
open MetricCollapse Surgery Manifolds
open scoped Yamabe.NormedInstances

section
variable {X Y : Type} [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]

/-- Image in the post-surgery space of a smaller closed-radius cover is compact. -/
theorem compact_image {e : ExceptionalChart X} {j : ℕ} {f : X ≃ Y}
    (hd : (surgery e j).IsSurgeryMarking f)
    {r : ℝ} (hr : r < e.width) :
    IsCompact ((f ∘ overlap e j) '' {x | ‖x.1‖ ≤ r}) := by
  let K : Set AmbientCapPoint := {z | ‖z.1‖ ≤ r}
  have hK : IsCompact K := by
    rw [show K = Metric.closedBall 0 r ×ˢ univ by ext; simp [K]]
    exact (isCompact_closedBall ..).prod isCompact_univ
  change IsCompact (((f ∘ (surgery e j).tube ∘ (surgery e j).twist) ∘ cover j) '' _)
  rw [image_comp, show {x : Cover | ‖x.1‖ ≤ r} = cover j ⁻¹' K by ext; simp [K, norm_cover],
    image_preimage_eq K (surjective_cover j)]
  exact hK.image_of_continuousOn (hd.new_continuous.mono (fun _ hz => lt_of_le_of_lt hz hr))

end

variable {X Y E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [Space X] [Model X E] [RegularModel X ⊤]
  [TopologicalSpace Y] [Space Y] [T2Space Y]

public theorem exists_plug {e : ExceptionalChart X} {s : FamilyField X} (he : CollapsesAtCorner e s)
    {j : ℕ} {f : X ≃ Y} (hd : (surgery e j).IsSurgeryMarking f) :
    ∃ z o, Nonempty (SurgeryExtension s f.symm z (f ∘ overlap e j) o) := by
  obtain ⟨r, hr, hw, ht⟩ := localDecomposition_overlap he j
  let S := surgery e j
  have hg : S.SurgeryConditions := surgery_admissible e j
  let chart := f ∘ overlap e j
  let o : Set Cover := {x | ‖x.1‖ < r}
  let Z := chart '' {x | ‖x.1‖ ≤ 0}
  have hz : f '' S.core ⊆ Z := by
    rw [hg.mark_core]
    rintro _ ⟨w, hm, rfl⟩
    obtain ⟨x, rfl⟩ := surjective_cover j w
    change (cover j x).1 = 0 at hm
    exact ⟨x, show ‖x.1‖ ≤ 0 by rw [← norm_cover j, hm, norm_zero], rfl⟩
  have hzone {x} (hx : x ∈ o) : cover j x ∈ S.zone :=
    (norm_cover j x).trans_lt (lt_of_lt_of_le hx hw)
  have hfib {x y} (hx : x ∈ o) (hy : y ∈ o) (h : chart x = chart y) :
      cover j x = cover j y ∧ ‖x.1‖ = ‖y.1‖ := by
    have heq := hg.new_injective f (hzone hx) (hzone hy) h
    exact ⟨heq, by rw [← norm_cover j, heq, norm_cover]⟩

  let B : ContDiffBump (0 : ℝ) :=
    ⟨(r / 2) ^ 2 / 2, (r / 2) ^ 2, by positivity, half_lt_self (by positivity)⟩

  exact ⟨Z, o, ⟨{
    closed := (compact_image hd e.pos).isClosed
    localDiffeomorphismAt_off_core := by
      intro y hy
      obtain ⟨x, rfl⟩ := f.surjective y
      have h := hd.mark_localDiffeomorphismAt x (fun hx => hy (hz ⟨x, hx, rfl⟩))
      exact (h.of_left (Eventually.of_forall f.symm_apply_apply)).symm.localDiffeomorphismAt
    injOn_compl := f.symm.injective.injOn
    open_o := isOpen_lt continuous_fst.norm continuous_const
    localDiffeomorphismAt_chart := fun x hx => (hd.new_localDiffeomorphismAt _ (hzone hx)).comp (localDiffeomorphismAt_cover j x)
    cover := image_mono (fun _ hx => lt_of_le_of_lt hx hr)
    V := coverVertical
    collapse_on_overlap := by
      intro x hx hn
      rw [show f.symm ∘ chart = overlap e j from funext fun _ => f.symm_apply_apply _]
      exact ht x hx (fun h => hn ⟨x, show ‖x.1‖ ≤ 0 by simp [h], rfl⟩)
    χ := fun x => B (‖x.1‖ ^ 2)
    regular_cutoff := by
      intro x _
      constructor
      · exact (Smooth.of_contDiff (B.contDiff.comp (contDiff_fst.norm_sq ℝ))).smoothAt
      · refine Eventually.of_forall fun p hp => ?_
        have : p.2.1 = p.1.1 := sub_eq_zero.mp (mem_coverVertical.mp hp)
        simp only [this]
    cutoff_mem_Icc := fun _ _ => ⟨B.nonneg, B.le_one⟩
    cutoff_one_near_core := by
      rintro x hx ⟨y, hy, heq⟩
      change ‖y.1‖ ≤ 0 at hy
      have hz0 : ‖x.1‖ = 0 :=
        (hfib hx (lt_of_le_of_lt hy hr) heq.symm).2.trans (le_antisymm hy (norm_nonneg _))
      have htend : Tendsto (fun w : Cover => ‖w.1‖ ^ 2) (𝓝 x) (𝓝 0) :=
        (continuousAt_fst.norm.pow 2).tendsto.trans_eq (by simp [hz0])
      exact htend.eventually B.eventuallyEq_one
    cutoff_support_subset := by
      have hc := compact_image hd ((half_lt_self hr).trans_le hw)
      refine (closure_minimal (image_mono ?_) hc.isClosed).trans
        (image_mono (fun x hx => lt_of_le_of_lt hx (half_lt_self hr)))
      rintro x ⟨_, hx⟩
      change ‖x.1‖ ^ 2 ∈ Function.support B at hx
      rw [B.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hx
      exact (sq_le_sq₀ (norm_nonneg _) (half_pos hr).le).mp hx.le
    gram := euclidean
    isGram := isGram_euclidean
    d := (0, 0, 1)
    d_mem := mem_coverVertical.mpr rfl
    d_ne := by simp
    deck := by
      intro x hx y hy h
      obtain ⟨heq, hn⟩ := hfib hx hy h
      obtain ⟨t, heq'⟩ := exists_deckRotation heq
      exact ⟨by rw [hn], rotation t, by simp [rotation_apply], euclidean_rotation t,
        Eventually.of_forall fun w => congrArg (f ∘ S.tube ∘ S.twist) (heq' w)⟩
  }⟩⟩

end Yamabe.LowerBound.Corner

end

end OAI
