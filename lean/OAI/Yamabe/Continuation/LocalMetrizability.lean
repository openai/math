module

public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.LocalAtTarget
import Mathlib.Analysis.Normed.Lp.lpSpace

namespace OAI

/-! Metrizability locally over a metrizable base. -/

set_option autoImplicit false

open Topology TopologicalSpace Function Set Filter lp
open scoped ENNReal

namespace Yamabe.Continuation.RationalCohomology

-- The usual distance-coordinate (Kuratowski) embedding.
private theorem kur (X : Type*) [TopologicalSpace X] [MetrizableSpace X] :
    ∃ e : X → lp (fun _ : X => ℝ) ∞, IsEmbedding e := by
  let := metrizableSpaceMetric X
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨0, (Isometry.of_dist_eq fun x => isEmptyElim x).isEmbedding⟩
  | inr h =>
    obtain ⟨x₀⟩ := h
    let e (x : X) : lp (fun _ : X => ℝ) ∞ :=
      ⟨_, memℓp_infty (f := fun z => dist x z - dist x₀ z)
        ⟨dist x x₀, by rintro _ ⟨z,rfl⟩; exact abs_dist_sub_le ..⟩⟩
    refine ⟨e, (Isometry.of_dist_eq fun x y => ?_).isEmbedding⟩
    rw [dist_eq_norm]
    apply le_antisymm
    · exact lp.norm_le_of_forall_le dist_nonneg fun z => by
        change |(_ - dist x₀ z) - (_ - dist x₀ z)| ≤ _
        rw [sub_sub_sub_cancel_right]
        exact abs_dist_sub_le ..
    · apply le_trans _ (lp.norm_apply_le_norm ENNReal.top_ne_zero (e x - e y) y)
      change _ ≤ |(dist x y - dist x₀ y) - (dist y y - dist x₀ y)|
      rw [sub_sub_sub_cancel_right, dist_self, sub_zero]
      exact le_abs_self _

private theorem bundle_maps {X ι : Type*} [TopologicalSpace X]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (f : ∀ i, X → E i) (hf : ∀ i, Continuous (f i))
    (hs : LocallyFinite (fun i => support (f i))) :
    ∃ F : X → lp E ∞, Continuous F ∧ ∀ x i, F x i = f i x := by
  classical
  let g (i : ι) (x : X) : lp E ∞ := lp.single ∞ i (f i x)
  have hg : LocallyFinite (fun i => support (g i)) :=
    hs.subset fun i x h h0 => h (by simp [g,h0])
  refine ⟨fun x => ∑ᶠ i, g i x,
    continuous_finsum (fun i => (lp.isometry_single i).continuous.comp (hf i)) hg, ?_⟩
  intro x i
  change lp.evalCLM ℝ E ∞ i _ = _
  rw [map_finsum _ (hg.point_finite x), finsum_eq_single _ i]
  · exact lp.single_apply_self (E := E) ∞ i _
  · intro j hj
    exact lp.single_apply_ne (E := E) ∞ j _ (Ne.symm hj)

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [MetrizableSpace B]

private theorem met_of_many {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {p : X → B} (hp : Continuous p)
    (f : ∀ i, X → E i) (hf : ∀ i, Continuous (f i))
    (hs : LocallyFinite (fun i => support (f i)))
    (hl : ∀ b : B, ∃ V : Opens B, b ∈ V ∧ ∃ i : ι,
      IsEmbedding ((p ⁻¹' ↑V).domRestrict (f i))) :
    MetrizableSpace X := by
  obtain ⟨F,hF,eF⟩ := bundle_maps f hf hs
  choose V hV i hi using hl
  let pair (x : X) := (p x,F x)
  have hc : Continuous pair := hp.prodMk hF
  let U (b : B) : Opens (B × lp E ∞) :=
    ⟨_, (V b).isOpen.preimage continuous_fst⟩
  have cover : IsOpenCover U := .mk (top_unique fun z _ => Opens.mem_iSup.mpr ⟨z.1,hV _⟩)
  refine IsEmbedding.metrizableSpace ((cover.isEmbedding_iff_restrictPreimage hc).mpr ?_)
  intro b
  refine IsEmbedding.of_comp hc.restrictPreimage
    ((lp.evalCLM ℝ E ∞ (i b)).continuous.comp continuous_subtype_val.snd) ?_
  change IsEmbedding (fun x : ↥(p ⁻¹' ↑(V b)) => F x.val (i b))
  simp only [eF]
  exact hi b

public theorem met_of_base {p : X → B} (hp : Continuous p)
    (hl : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ MetrizableSpace ↥(p ⁻¹' U)) :
    MetrizableSpace X := by
  classical
  let := metrizableSpaceMetric B
  choose U ho hu hm using hl
  obtain ⟨φ,hφ⟩ := BumpCovering.exists_isSubordinate isClosed_univ U ho
    (fun b _ => mem_iUnion.mpr ⟨b,hu b⟩)
  let P i := p ⁻¹' U i
  choose e he using fun i => @kur ↥(P i) _ (hm i)
  let E i := ↥(lp (fun _ : P i => ℝ) ∞)
  let v (i : B) (x : X) : E i := if h : x ∈ P i then e i ⟨x,h⟩ else 0
  let f (i : B) (x : X) : E i := φ i (p x) • v i x
  refine met_of_many hp f (fun i => ?_) ?_ ?_
  · have hv : ContinuousOn (v i) (P i) := by
      rw [continuousOn_iff_continuous_domRestrict, show (P i).domRestrict (v i) = e i from
        funext fun x => dite_eq_left x.property]
      exact (he i).continuous
    refine continuous_of_tsupport fun x hx => ?_
    have hs := tsupport_comp_subset_preimage _ hp
      (tsupport_smul_subset_left (φ i ∘ p) (v i) hx)
    exact (((φ i).continuous.comp hp).continuousAt).smul
      (hv.continuousAt (((ho i).preimage hp).mem_nhds (hφ i hs)))
  · refine (φ.locallyFinite.preimage_continuous hp).subset fun i x hx => ?_
    exact fun h : φ i (p x) = 0 => hx (by simp [f,h])
  · intro b
    let i := φ.ind b trivial
    obtain ⟨V,hV,ov,bv⟩ := mem_nhds_iff.mp (φ.eventuallyEq_one b trivial)
    have h1 : ∀ z ∈ V, φ i z = 1 := fun _ hz => hV hz
    have hU : p ⁻¹' V ⊆ P i :=
      fun x hx => hφ i (subset_tsupport _ (show φ i (p x) ≠ 0 by rw [h1 _ hx]; simp))
    refine ⟨⟨V,ov⟩,bv,i,?_⟩
    have ee : (p ⁻¹' V).domRestrict (f i) = e i ∘ inclusion hU := by
      ext1 x
      change φ i (p x) • v i x = _
      rw [h1 _ x.property, one_smul]
      exact dite_eq_left (hU x.property)
    exact ee.symm ▸ (he i).comp (IsEmbedding.inclusion hU)

end Yamabe.Continuation.RationalCohomology

end OAI
