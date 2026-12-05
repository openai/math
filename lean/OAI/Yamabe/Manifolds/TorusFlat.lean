module

public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Manifolds.BundleTangent
import Mathlib.Analysis.Calculus.FDeriv.Add

namespace OAI

/-!
# Torus tangent bundle

The centred charts have identity transition derivative, so the tangent
bundle is trivial. Even as *raw frame data*, including off-patch junk, we
get literal equality: if the transition across the cut is not differentiable
its bundled derivative is zero, hence the tangentBundle constructor still uses frame one.
-/

open Filter Set Topology

noncomputable section
namespace Yamabe.Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine transition law in normalized cut scale: small displacements
visible in two preferred charts are identical, even comparing off patch. -/
public class FlatChart (X : Type*) [outParam (TopologicalSpace X)] [outParam (Space X)]
    {E : outParam (Type*)} [outParam (Model X E)] [outParam (NormedAddCommGroup E)] : Prop where
  displacement (a b y z : X) : ‖coord a y - coord a z‖ < 1/2 →
    ‖coord b y - coord b z‖ < 1/2 → coord a y - coord a z = coord b y - coord b z

private lemma cut (f : E → E) (s : Set E) (x : E) (hu : UniqueDiffWithinAt ℝ s x)
    (h : ∀ v ∈ s, ‖v - x‖ < 1/2 → ‖f v - f x‖ < 1/2 → f v - f x = v - x) :
    fderivWithin ℝ f s x = ContinuousLinearMap.id ℝ E ∨ fderivWithin ℝ f s x = 0 := by
  by_cases hf : DifferentiableWithinAt ℝ f s x
  · have he : f =ᶠ[𝓝[s] x] fun v => v - x + f x := by
      have hx : ∀ᶠ v in 𝓝[s] x, ‖v - x‖ < 1/2 :=
        ((continuousWithinAt_id.sub continuousWithinAt_const).norm).eventually
          (gt_mem_nhds (by simp))
      have hy : ∀ᶠ v in 𝓝[s] x, ‖f v - f x‖ < 1/2 :=
        (hf.continuousWithinAt.sub continuousWithinAt_const).norm.eventually
          (gt_mem_nhds (by simp))
      filter_upwards [self_mem_nhdsWithin, hx, hy] with v hv ha hb
      exact sub_eq_iff_eq_add.mp (h _ hv ha hb)
    left
    rw [he.fderivWithin_eq (by simp), fderivWithin_add_const, fderivWithin_sub_const,
      fderivWithin_fun_id hu]
  · exact .inr (fderivWithin_zero_of_not_differentiableWithinAt hf)

private lemma flat {X : Type*} [TopologicalSpace X] [Space X] [Model X E]
    (h : ∀ x y : X, diff (coord x) y = ContinuousLinearMap.id ℝ E ∨ diff (coord x) y = 0) :
    tangentBundle X = 1 := by
  apply Bundle.ext
  funext x y
  rw [tangentBundle, Bundle.frame_one]
  dsimp only
  split
  next hi =>
    have he v : hi.choose v = diff (coord x) y v :=
      congrArg (fun L : E →L[ℝ] E => L v) hi.choose_spec
    apply ContinuousLinearEquiv.ext
    funext v
    apply hi.choose.injective
    rcases h x y with hv | hv
    · rw [hi.choose.apply_symm_apply, he]
      exact (congrArg (fun L : E →L[ℝ] E => L v) hv).symm
    · have hzero t : hi.choose t = 0 :=
        (he t).trans (congrArg (fun L : E →L[ℝ] E => L t) hv)
      exact (hzero _).trans (hzero _).symm
  · rfl

variable {X : Type*} [TopologicalSpace X] [Space X] [Model X E]

private lemma tangentBundle_aux [FlatChart X]
    (h : ∀ y : X, coord y y ∈ leafTarget y ∧ UniqueDiffOn ℝ (leafTarget y) ∧
      ∀ v ∈ leafTarget y, coord y (inverseCoord y v) = v) : tangentBundle X = 1 := by
  apply flat
  intro a b
  obtain ⟨hx, hu, he⟩ := h b
  rw [diff, diffWithin, leafTargetOn, inter_univ, ← leafTarget]
  apply cut _ _ _ (hu _ hx)
  intro v hv h1 h2
  simpa only [he v hv, he _ hx] using!
    FlatChart.displacement a b (inverseCoord b v) (inverseCoord b (coord b b)) h2
      (by simpa only [he v hv, he _ hx] using h1)

public section

variable (X) in
lemma tangentBundle_flat [FlatChart X] [RegularModel X 1] : tangentBundle X = 1 := by
  refine tangentBundle_aux (fun y =>
    ⟨⟨y, ⟨RegularModel.mem 1 y, rfl⟩, rfl⟩, RegularModel.uniqueDiff 1 y y, ?_⟩)
  rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
  change Space.parameter z = Space.parameter y at hz'
  rw [inverseCoord, ← hz']
  exact congrArg (coord y) (RegularModel.leftInv 1 y hz)

instance (priority := 20) : FlatChart E where
  displacement _ _ _ _ _ _ := rfl

instance : FlatChart UnitAddCircle where
  displacement a b y z ha hb := by
    exact (circleLog_coe ha).symm.trans <| Eq.trans
      (by simp [coord_circle]) (circleLog_coe hb)

omit [NormedSpace ℝ E] in
instance {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
    [NormedAddCommGroup F] [FlatChart X] [FlatChart Y] : FlatChart (X × Y) where
  displacement a b y z ha hb :=
    Prod.ext
      (FlatChart.displacement a.1 b.1 y.1 z.1 ((norm_fst_le _).trans_lt ha) ((norm_fst_le _).trans_lt hb))
      (FlatChart.displacement a.2 b.2 y.2 z.2 ((norm_snd_le _).trans_lt ha) ((norm_snd_le _).trans_lt hb))

omit [NormedSpace ℝ E] in
instance (priority := 5) {p : X → Prop} [FlatChart X] : FlatChart (Subtype p) where
  displacement a b y z := FlatChart.displacement a.val b.val y.val z.val

omit [NormedSpace ℝ E] in
instance {P : Type*} [TopologicalSpace P] [FlatChart X] : FlatChart (Param P × X) where
  displacement a b y z := FlatChart.displacement a.2 b.2 y.2 z.2

variable {ι : Type*} [Fintype ι]

instance {Y F : ι → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, Space (Y i)]
    [∀ i, Model (Y i) (F i)] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, FlatChart (Y i)] : FlatChart (∀ i, Y i) where
  displacement a b y z ha hb :=
    funext fun i => FlatChart.displacement (a i) (b i) (y i) (z i)
      ((norm_le_pi_norm _ i).trans_lt ha) ((norm_le_pi_norm _ i).trans_lt hb)

lemma tangentBundle_circle : tangentBundle UnitAddCircle = 1 :=
  tangentBundle_flat _

lemma tangentBundle_torus : tangentBundle (UnitAddTorus ι) = 1 := by
  apply tangentBundle_aux
  intro y
  rw [leafTarget_torus]
  refine ⟨by simp [coord_torus], Metric.isOpen_ball.uniqueDiffOn, fun v hv => ?_⟩
  rw [coord_torus, inverseCoord_torus, add_sub_cancel_right, torusLog_torusQuotient]
  simpa [Metric.mem_ball] using hv

end

end Yamabe.Manifolds

end

end OAI
