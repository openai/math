module

public import OAI.Yamabe.Manifolds.Riemannian.Families
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.ProductModel

namespace OAI

/-!
# Regularity of families
-/

public section

noncomputable section
namespace Yamabe.Manifolds

open Filter Set Topology
open scoped Yamabe.NormedInstances

set_option autoImplicit false
set_option maxSynthPendingDepth 8

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Type*} [TopologicalSpace T] [Space T]
  {m n : ℕ∞}
  {x : X} {s : Set X}
  {p : T} {U : Type*} [TopologicalSpace U] [Space U] {q : U} {φ : U → T}

namespace Riemannian

variable {g : T → Riemannian X}

lemma MetricFamilyWithin.smoothMetricWithin (h : MetricFamilyWithin n g s p x) :
    (g p).SmoothMetricWithin n s x := by
  have hs : SmoothWithin n (Prod.mk p) s x := smoothWithin_const.prodMk smoothWithin_id
  have hm : MapsTo (Prod.mk p) s (Prod.snd ⁻¹' s) := fun _ => id
  have hh := Bundle.SmoothFiberMetricWithin.comp (f := Prod.mk p) (y := x) h hs hm
  exact hh

lemma MetricFamilyWithin.const {g : Riemannian X} (h : g.SmoothMetricWithin n s x) :
    MetricFamilyWithin n (fun _ => g) s p x := by
  have hs : SmoothWithin n Prod.snd (Prod.snd ⁻¹' s) (p,x) := smoothWithin_snd
  have hm : MapsTo (@Prod.snd T X) (Prod.snd ⁻¹' s) s := fun _ => id
  have hh := Bundle.SmoothFiberMetricWithin.comp (f := Prod.snd) (y := (p,x)) h hs hm
  exact hh

lemma MetricFamilyWithin.comp (h : MetricFamilyWithin n g s (φ q) x) (hφ : SmoothAt n φ q) :
    MetricFamilyWithin n (g ∘ φ) s q x := by
  have hs : SmoothWithin n (fun z => (φ z.1, z.2)) (Prod.snd ⁻¹' s) (q,x) :=
    (SmoothAt.comp_smoothWithin (f := Prod.fst) hφ smoothWithin_fst).prodMk smoothWithin_snd
  have hm : MapsTo (fun z => (φ z.1, z.2)) (Prod.snd ⁻¹' s) (Prod.snd ⁻¹' s) := fun _ => id
  have hh := Bundle.SmoothFiberMetricWithin.comp (f := (fun z : U × X => (φ z.1, z.2))) (y := (q,x)) h hs hm
  exact hh

-- preserve alias across SmoothFiberMetricWithin combinators
lemma MetricFamilyWithin.of_le (h : MetricFamilyWithin n g s p x) (hm : m ≤ n) :
    MetricFamilyWithin m g s p x :=
  Bundle.SmoothFiberMetricWithin.of_le h hm

lemma MetricFamilyWithin.mono (h : MetricFamilyWithin n g s p x) {r : Set X} (hrs : r ⊆ s) :
    MetricFamilyWithin n g r p x :=
  Bundle.SmoothFiberMetricWithin.mono h (preimage_mono hrs)

end Riemannian

namespace Solder

variable {V : Type*} [NormedAddCommGroup V]

section Vector

variable [NormedSpace ℝ V] {P : VectorBundle X V} {θ : T → Solder X V}

lemma RegularFamilyWithin.smoothSectionWithin (h : RegularFamilyWithin P n θ s p x) :
    (((tangentBundle X).hom P).pull Prod.snd).SmoothSectionWithin n (fun z => θ z.1 z.2) (Prod.snd ⁻¹' s) (p,x) := h.1

lemma RegularFamilyWithin.regularWithin (h : RegularFamilyWithin P n θ s p x) :
    (θ p).RegularWithin P n s x := by
  have hs : SmoothWithin n (Prod.mk p) s x := smoothWithin_const.prodMk smoothWithin_id
  have hm : MapsTo (Prod.mk p) s (Prod.snd ⁻¹' s) := fun _ => id
  have h' := Bundle.SmoothSectionWithin.pull (p := Prod.mk p) (y := x) h.smoothSectionWithin hs hm
  refine ⟨h', ?_⟩
  exact (hs.insert_self.continuousWithinAt.tendsto_nhdsWithin (hm.insert _)).eventually h.2

lemma RegularFamilyWithin.const {θ : Solder X V} (h : θ.RegularWithin P n s x) :
    RegularFamilyWithin P n (fun _ => θ) s p x := by
  have hs : SmoothWithin n Prod.snd (Prod.snd ⁻¹' s) (p,x) := smoothWithin_snd
  have hm : MapsTo (@Prod.snd T X) (Prod.snd ⁻¹' s) s := fun _ => id
  have h' := Bundle.SmoothSectionWithin.pull (p := (@Prod.snd T X)) (y := (p,x)) h.smoothSectionWithin hs hm
  refine ⟨h', ?_⟩
  exact (hs.insert_self.continuousWithinAt.tendsto_nhdsWithin (hm.insert _)).eventually h.2

lemma RegularFamilyWithin.comp (h : RegularFamilyWithin P n θ s (φ q) x) (hφ : SmoothAt n φ q) :
    RegularFamilyWithin P n (θ ∘ φ) s q x := by
  have hs : SmoothWithin n (fun z => (φ z.1, z.2)) (Prod.snd ⁻¹' s) (q,x) :=
    (SmoothAt.comp_smoothWithin (f := Prod.fst) hφ smoothWithin_fst).prodMk smoothWithin_snd
  have hm : MapsTo (fun z => (φ z.1, z.2)) (Prod.snd ⁻¹' s) (Prod.snd ⁻¹' s) := fun _ => id
  have h' := Bundle.SmoothSectionWithin.pull (p := (fun z : U × X => (φ z.1, z.2))) (y := (q,x)) h.smoothSectionWithin hs hm
  refine ⟨h', ?_⟩
  exact (hs.insert_self.continuousWithinAt.tendsto_nhdsWithin (hm.insert _)).eventually h.2

lemma RegularFamilyWithin.of_le (h : RegularFamilyWithin P n θ s p x) (hm : m ≤ n) :
    RegularFamilyWithin P m θ s p x :=
  ⟨h.smoothSectionWithin.of_le hm, h.2⟩

lemma RegularFamilyWithin.mono (h : RegularFamilyWithin P n θ s p x) {r : Set X} (hrs : r ⊆ s) :
    RegularFamilyWithin P n θ r p x :=
  ⟨h.smoothSectionWithin.mono (preimage_mono hrs),
    h.2.filter_mono (nhdsWithin_mono _ (insert_subset_insert (preimage_mono hrs)))⟩

lemma regularFamilyWithin_of_invertible [CompleteSpace E]
    (h : (((tangentBundle X).hom P).pull Prod.snd).SmoothSectionWithin n (fun z => θ z.1 z.2) (Prod.snd ⁻¹' s) (p,x))
    (hi : (θ p x).IsInvertible) :
    RegularFamilyWithin P n θ s p x := by
  rw [← Bundle.hom_pull] at h
  exact ⟨h, h.insert_self.eventually_isInvertible hi⟩

lemma RegularFamilyWithin.eventually [RegularModel X ⊤] [FiniteDimensional ℝ E]
    (h : RegularFamilyWithin P n θ s p x) (hx : x ∈ s) (hP : P.RegularWithin n s x) :
    ∀ᶠ z in 𝓝[Prod.snd ⁻¹' s] (p,x), RegularFamilyWithin P n θ s z.1 z.2 := by
  have hi := h.2
  rw [insert_eq_of_mem (show (p,x) ∈ Prod.snd ⁻¹' s from hx)] at hi
  have hg := ((regular_tangentBundle X).regularWithin.hom hP).pull (a := Prod.snd)
    (u := Prod.snd ⁻¹' s) (y := (p,x)) smoothWithin_snd (fun _ => id)
  filter_upwards [h.smoothSectionWithin.eventually hg, hi] with z hv hi'
  exact regularFamilyWithin_of_invertible hv hi'

section Pull

variable {Y : Type*} [TopologicalSpace Y] [Space Y]
  {F : Type*} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {t : Set Y} {f : X → Y} {Q : VectorBundle Y V}
  [RegularModel X ⊤] [RegularModel Y ⊤] [CompleteSpace E]

lemma RegularFamilyWithin.pullWithin {θ : T → Solder Y V} (h : RegularFamilyWithin Q n θ t p (f x))
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin (n+1) f s x) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t)
    (hi : (diffWithin f s x).IsInvertible) :
    RegularFamilyWithin (Q.pull f) n (fun q => (θ q).pullWithin f s) s p x := by
  refine regularFamilyWithin_of_invertible ?_ (h.regularWithin.isInvertible.comp hi)
  have hπ : SmoothWithin n Prod.snd (Prod.snd ⁻¹' s) (p,x) := smoothWithin_snd
  have mp : MapsTo (@Prod.snd T X) (Prod.snd ⁻¹' s) s := fun _ => id
  let F' : T × X → T × Y := fun z => (z.1, f z.2)
  have hsF : SmoothWithin n F' (Prod.snd ⁻¹' s) (p,x) :=
    smoothWithin_fst.prodMk ((hf.of_le le_self_add).comp (f := Prod.snd) hπ mp)
  have hmF : ∀ᶠ z in 𝓝[Prod.snd ⁻¹' s] (p,x), F' z ∈ Prod.snd ⁻¹' t :=
    (hπ.continuousWithinAt.tendsto_nhdsWithin mp).eventually hm
  have hv := Bundle.SmoothSectionWithin.pull' (p := F') (y := (p,x)) h.smoothSectionWithin hsF hmF
  have hd := (hf.smoothSectionWithin_diffWithin le_rfl hx hs).pull (p := Prod.snd) (y := (p,x)) hπ mp
  rw [← Bundle.hom_pull, ← Bundle.hom_pull] at hv
  rw [← Bundle.hom_pull] at hd
  have hh := hv.clm_comp hd
  exact hh

lemma RegularFamilyAt.pull {θ : T → Solder Y V} (h : RegularFamilyAt Q n θ p (f x))
    (hf : SmoothAt (n+1) f x) (hi : (diff f x).IsInvertible) :
    RegularFamilyAt (Q.pull f) n (fun q => (θ q).pull f) p x :=
  RegularFamilyWithin.pullWithin h (mem_univ _) uniqueDiffOnLeaves_univ hf (.of_forall fun _ => mem_univ _) hi

end Pull

end Vector

variable [InnerProductSpace ℝ V]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [OrthogonalAction G V]
  {P : Bundle X G} {θ : T → Solder X V}

lemma RegularFamilyWithin.metric [FiniteDimensional ℝ E]
    (h : P.SolderFamilyWithin n θ s p x) :
    Riemannian.MetricFamilyWithin n (fun p => (θ p).metric) s p x := by
  have hv := h.smoothSectionWithin
  rw [← Bundle.hom_pull] at hv
  exact (OrthogonalAction.smoothFiberMetric (P.pull (@Prod.snd T X)) V).smoothFiberMetricWithin.pull hv h.regularWithin.isInvertible.injective

lemma RegularFamilyWithin.metric_one [FiniteDimensional ℝ E]
    (h : RegularFamilyWithin 1 n θ s p x) :
    Riemannian.MetricFamilyWithin n (fun p => (θ p).metric) s p x := by
  have hv := h.smoothSectionWithin
  rw [← Bundle.hom_pull] at hv
  exact (Bundle.smoothFiberMetricWithin_const (.std V)).pull hv h.regularWithin.isInvertible.injective

lemma solderFamilyWithin_one :
    (1 : Bundle X G).SolderFamilyWithin n θ s p x ↔ RegularFamilyWithin 1 n θ s p x := by
  rw [Bundle.SolderFamilyWithin, Bundle.push_one]

lemma solderFamilyAt_one :
    (1 : Bundle X G).SolderFamilyAt n θ p x ↔ RegularFamilyAt 1 n θ p x :=
  solderFamilyWithin_one

lemma solderFamilyOn_one :
    (1 : Bundle X G).SolderFamilyOn n θ s ↔ RegularFamilyOn 1 n θ s := by
  rw [Bundle.SolderFamilyOn, Bundle.push_one]

lemma solderFamily_one :
    (1 : Bundle X G).SolderFamily n θ ↔ RegularFamily 1 n θ := by
  rw [Bundle.SolderFamily, Bundle.push_one]

end Solder

end Yamabe.Manifolds

end

end

end OAI
