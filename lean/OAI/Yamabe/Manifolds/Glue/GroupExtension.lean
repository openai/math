module

public import OAI.Yamabe.Manifolds.Tube.Gluing
public import OAI.Yamabe.Manifolds.SmoothBumps
public import OAI.Yamabe.Manifolds.Lie.Structure
public import OAI.Yamabe.TorusCap.NullHomotopy
import OAI.Yamabe.Manifolds.Tube.Basic
import OAI.Yamabe.Manifolds.ExtensionGlobal
import OAI.Yamabe.Manifolds.SmoothApproximation
import OAI.Yamabe.Manifolds.Lie.Model

/-!
Extend smooth vector-valued and null-homotopic group-valued maps from one piece of a glued
manifold.
-/

namespace OAI

noncomputable section

namespace Yamabe.Manifolds.Glue.Regular

open Set Filter Topology

variable {E D X Y : Type*}
  [TopologicalSpace E] [Space E] [TopologicalSpace D] [Space D]
  [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
  [HasSmoothBumps ⊤ X] [LindelofSpace X]
  {g : Glue E D X Y} (hg : g.Regular)

private theorem inward {a : ℝ} (ha : 0 < a) :
    ∃ q : ℝ → ℝ, Smooth ⊤ q ∧ q =ᶠ[𝓝 0] id ∧ MapsTo q (Ici 0) (Ico 0 a) := by
  obtain ⟨χ, hχ, hs, he, hb⟩ := HasSmoothBumps.bump (n := ⊤) (Iio_mem_nhds ha)
  refine ⟨fun t ↦ χ t * t, hχ.mul smooth_id, he.mono (by simp +contextual), fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact mul_nonneg (hb t).1 ht
  · by_cases h : t ∈ tsupport χ
    · exact (mul_le_of_le_one_left ht (hb t).2).trans_lt (hs h)
    · simpa [image_eq_zero_of_notMem_tsupport h] using ha

include hg

/-- Extend a smooth vector-valued map from the right side of a glue. -/
public theorem extend_right_vector
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : D → V} (hf : Smooth ⊤ f) :
    ∃ F : X → V, Smooth ⊤ F ∧ ∀ d, F (g.right d) = f d := by
  suffices ∃ F, Smooth ⊤ F ∧ EqOn F (f ∘ g.rightInv) (range g.right) by
    obtain ⟨F, hF, e⟩ := this
    exact ⟨F, hF, fun d ↦ (e (mem_range_self d)).trans (congrArg _ (g.right_inv d))⟩
  apply extend_smooth_of_local hg.closed_right
  rintro _ ⟨d, rfl⟩
  by_cases hd : d ∉ g.rightTube.seam
  · exact ⟨_, hf.comp_smoothAt (hg.smoothAt_rightInv hd), .rfl⟩
  obtain ⟨y, rfl⟩ := not_not.mp hd
  rw [g.right_mid]
  -- Extend to both sides of the seam in tube coordinates.
  obtain ⟨q, sq, eq0, mq⟩ := inward g.rightTube.width_pos
  have hs : SmoothOn ⊤ (fun z ↦ f (g.rightTube (q z.1, z.2))) (Ici 0 ×ˢ univ) := by
    refine hf.comp_smoothOn (hg.regular_rightTube.smoothOn.comp ((sq.comp smooth_fst).prodMk smooth_snd).smoothOn ?_)
    rintro z hz
    rw [Tube.mem_domain, Tube.span, g.rightTube_side]
    exact mq hz.1
  obtain ⟨u, su, eu⟩ := hs.extend_Ici
  have hy := g.tube.seam_subset (g.tube.centralSlice_mem y)
  have ht := hg.tube.smoothAt_inv hy
  have ht' : Tendsto (fun x ↦ (g.tube.inv x).1) (𝓝 (g.tube.centralSlice y)) (𝓝 0) := by
    simpa only [ContinuousAt, Tube.inv_centralSlice] using ht.fst.continuousAt
  refine ⟨_, su.comp_smoothAt ht, eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [ht'.eventually eq0, hg.tube.mem_nhds hy] with x hq hx hx'
  let z := g.tube.inv x
  have e : g.tube z = x := g.tube.embedding_inv hx
  have hz : z ∈ g.rightTube.domain :=
    (g.tube_mem_right (g.tube.mapsTo_inv hx)).mp (by rwa [e])
  calc
    u z = f (g.rightTube (q z.1, z.2)) := eu ⟨(g.rightTube_dom.mp hz).2, trivial⟩
    _ = f (g.rightTube z) := by rw [show q z.1 = z.1 from hq]
    _ = f (g.rightInv x) := congrArg f (by rw [← e, ← g.right_emb hz, g.right_inv])

variable [CompactSpace D] {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

private theorem extension_locally_constant {H : ℝ × D → G} (hH : Smooth ⊤ H) :
    IsLocallyConstant (fun t ↦ ∃ F : X → G, Smooth ⊤ F ∧ ∀ d, F (g.right d) = H (t, d)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  -- For times s near t the quotient is uniformly in the exp chart.
  let q (z : ℝ × D) := (H (t, z.2))⁻¹ * H z
  have sq : Smooth ⊤ q := (hH.comp (smooth_const.prodMk smooth_snd)).ginv.gmul hH
  have near : ∀ᶠ s in 𝓝 t, ∀ d ∈ (univ : Set D),
      SmoothAt ⊤ (Lie.log G) (q (s, d)) ∧ Lie.exp G (Lie.log G (q (s, d))) = q (s, d) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually (fun d _ ↦ ?_)
    have e : q (t, d) = 1 := inv_mul_cancel _
    exact (e ▸ sq.continuous.tendsto (t, d) : Tendsto q _ (𝓝 1)).eventually
      ((Lie.smoothAt_log G).eventually.and (Lie.exp_log_ee G))
  filter_upwards [near] with s hs
  -- Extend the quotient to switch slices in either direction.
  have sl : Smooth ⊤ (fun d ↦ Lie.log G (q (s, d))) :=
    fun d ↦ (hs d trivial).1.comp_of_eq (sq.comp (smooth_const.prodMk smooth_id) d) rfl
  obtain ⟨v, sv, ev⟩ := hg.extend_right_vector sl
  let u := Lie.exp G ∘ v
  have su : Smooth ⊤ u := (Lie.smooth_exp G).comp sv
  have eq (d) : H (t, d) * u (g.right d) = H (s, d) := by
    rw [show u (g.right d) = q (s, d) from (congrArg _ (ev d)).trans (hs d trivial).2]
    exact mul_inv_cancel_left _ _
  apply propext
  constructor
  · rintro ⟨F, sf, ef⟩
    exact ⟨fun x ↦ F x * (u x)⁻¹, sf.gmul su.ginv,
      fun d ↦ mul_inv_eq_of_eq_mul ((ef d).trans (eq d).symm)⟩
  · rintro ⟨F, sf, ef⟩
    exact ⟨fun x ↦ F x * u x, sf.gmul su, fun d ↦ by simp only [ef, eq]⟩

open scoped LieCharts in
/-- Extend a nullhomotopic smooth Lie group valued map from the compact right side. -/
public theorem extend_right_null [SecondCountableTopology D] [HasSmoothBumps ⊤ D]
    {f : D → G} (hf : Smooth ⊤ f) (hn : TorusCap.HomotopicToOne f) :
    ∃ F : X → G, Smooth ⊤ F ∧ ∀ d, F (g.right d) = f d := by
  obtain ⟨H, hH, h0, h1⟩ := exists_smooth_homotopy hf (smooth_const (y := 1))
    ((TorusCap.HomotopicToOne.iff_homotopic _).mp hn)
  simpa only [h0] using
    ((hg.extension_locally_constant hH).apply_eq_of_preconnectedSpace 1 0).mp
      ⟨fun _ ↦ 1, smooth_const, fun d ↦ (h1 d).symm⟩

end Yamabe.Manifolds.Glue.Regular

end

end OAI
