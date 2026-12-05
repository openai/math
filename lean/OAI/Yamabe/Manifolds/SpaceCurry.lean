module

public import OAI.Yamabe.Manifolds.SpaceParameters
public import OAI.Yamabe.Manifolds.Parametric.Curry
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
# Currying a compact parameter of a smooth family

A family of smooth functions with parameter in a compact Hausdorff space
can be viewed as a smooth function valued in a continuous-function space,
and conversely in finite dimension. This is useful for integrating, solving
integral equations etc. with smooth parameters.

We glue local representatives by continuous partitions of unity on the
parameter space.
-/

open Filter Set
open scoped Topology

public section
namespace Yamabe.Manifolds
open Space

variable {K X F : Type*} [TopologicalSpace K] [TopologicalSpace X] [Space X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set X} {x : X} {n : ℕ∞}
  {f : X → K → F}

section Glue

private def IsLocalRepresentative (n : ℕ∞) (f : X → K → F) (s : Set X) (x : X)
    (g : parameters X × K → ambient X → F) (k : K) : Prop :=
  Parametric n g (parameter x, k) (embedding x x) ∧
  ∀ᶠ z in 𝓝[s] x ×ˢ 𝓝 k,
    g (parameter z.1, z.2) (embedding x z.1) = f z.1 z.2

private theorem open_rep (g : parameters X × K → ambient X → F) :
    IsOpen {k | IsLocalRepresentative n f s x g k} := by
  apply isOpen_iff_mem_nhds.mpr
  intro k hk
  change ∀ᶠ l in 𝓝 k, IsLocalRepresentative n f s x g l
  refine (((tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds tendsto_const_nhds).eventually
    hk.1.eventually).and ?_
  obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.mp hk.2
  filter_upwards [eventually_eventually_nhds.mpr hv] with l hl
  exact mem_prod_iff.mpr ⟨u, hu, v, hl, huv⟩

private theorem parametric_partitionOfUnity (ρ : PartitionOfUnity K K univ)
    (g : K → parameters X × K → ambient X → F) (p : parameters X × K) (z : ambient X)
    (t : Finset K) (hg : ∀ i ∈ t, Parametric n (g i) p z) :
    Parametric n (fun q a => ∑ i ∈ t, ρ i q.2 • g i q a) p z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp_rw [Finset.sum_empty]; exact Parametric.const
  | @insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    have hc : Parametric n (fun q _ => ρ i q.2) p z :=
      Parametric.param (Eventually.of_forall fun _ => ((ρ i).continuous.comp continuous_snd).continuousAt)
    exact ((hc.prodMk (hg i (by simp))).post contDiff_smul).add
      (ih (fun j hj => hg j (by simp [hj])))

private theorem glue_rep [NormalSpace K] [ParacompactSpace K]
    (h : ∀ k, ∃ g, IsLocalRepresentative n f s x g k) :
    ∃ g, ∀ k, IsLocalRepresentative n f s x g k := by
  choose g hg using h
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i => {k | IsLocalRepresentative n f s x (g i) k}) (fun _ => open_rep _)
    (fun k _ => mem_iUnion.mpr ⟨k, hg k⟩)
  let G (q : parameters X × K) (a : ambient X) := ∑ᶠ i, ρ i q.2 • g i q a
  refine ⟨G, fun k => ?_⟩
  obtain ⟨t, u, hu, hu₁, hu₂⟩ :=
    PartitionOfUnity.exists_finset_nhds_support_subset hρ (fun _ => open_rep _) k
  have ht i (hi : i ∈ t) : IsLocalRepresentative n f s x (g i) k :=
    mem_iInter₂.mp (hu₁ (mem_of_mem_nhds hu)) i hi
  have hG (q : parameters X × K) (hq : q.2 ∈ u) a :
      G q a = ∑ i ∈ t, ρ i q.2 • g i q a :=
    finsum_eq_sum_of_support_subset _
      (Function.support_smul_subset_left _ _ |>.trans (hu₂ q.2 hq))
  constructor
  · refine (parametric_partitionOfUnity ρ g _ _ t (fun i hi => (ht i hi).1)).congr ?_
    filter_upwards [continuousAt_fst.snd hu] with z hz
    exact (hG _ hz _).symm
  · filter_upwards [tendsto_snd hu, (eventually_all_finset t).mpr (fun i hi => (ht i hi).2)]
      with z hz hz'
    have hsum : ∑ i ∈ t, ρ i z.2 = 1 := by
      rw [← finsum_eq_sum_of_support_subset _ (hu₂ _ hz)]
      exact ρ.sum_eq_one (mem_univ _)
    rw [hG (parameter z.1, z.2) hz]
    conv_rhs => rw [← one_smul ℝ (f ..), ← hsum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i hi => by rw [hz' i hi]

end Glue

section Curry

private theorem get_rep {k : K}
    (h : Fits n (fun z : X × Param K => f z.1 z.2) (s ×ˢ univ) (x, k))
    {m : ℕ} (hm : ↑m ≤ n) :
    ∃ g, IsLocalRepresentative m f s x g k := by
  obtain ⟨g, hg, he⟩ := h.chart m hm
  let z := embedding (X := Param K) k k
  change Parametric m (P := parameters X × K) (E := ambient X × ambient (Param K)) (F := F)
    g (parameter x, k) (embedding x x, z) at hg
  rw [nhdsWithin_prod_eq (y := (show Param K from k)), nhdsWithin_univ] at he
  exact ⟨_, hg.comp (f := fun _ a => (a, z)) (Parametric.id.prodMk Parametric.const), he⟩

variable [CompactSpace K] [T2Space K]

private theorem fits_toContinuousMap (hx : x ∈ s)
    (h : ∀ k, Fits n (fun z : X × Param K => f z.1 z.2) (s ×ˢ univ) (x, k)) :
    Fits n (fun y => toContinuousMap (f y)) s x := by
  rw [fits_into_norm_iff hx]
  intro m hm
  obtain ⟨g, hg⟩ := glue_rep (fun k : K => get_rep (h k) hm)
  let G p a k := g (p, k) a
  refine ⟨_, Parametric.curry_toContinuousMap (f := G) (fun k => (hg k).1), ?_⟩
  filter_upwards [eventually_all_compact (r := fun y k => G (parameter y) (embedding x y) k = f y k)
    (fun k => (hg k).2)] with y hy
  exact congrArg toContinuousMap (funext hy)

theorem SmoothWithin.curry_toContinuousMap (hx : x ∈ s)
    (h : ∀ k, SmoothWithin n (fun z : X × Param K => f z.1 z.2) (s ×ˢ univ) (x, k)) :
    SmoothWithin n (fun y => toContinuousMap (f y)) s x := by
  have hall : ∀ᶠ y in 𝓝[s] x, ∀ k : K,
      Fits n (fun z : X × Param K => f z.1 z.2) (s ×ˢ univ) (y, k) := by
    refine eventually_all_compact (K := K) (fun k => ?_)
    have ht := (h k).test
    rw [insert_eq_of_mem (by exact ⟨hx, trivial⟩), nhdsWithin_prod_eq (y := (show Param K from k)), nhdsWithin_univ] at ht
    exact ht
  constructor
  rw [insert_eq_of_mem hx]
  filter_upwards [hall, eventually_mem_nhdsWithin] with y hy hys
  exact fits_toContinuousMap hys hy

theorem SmoothAt.curry_toContinuousMap
    (h : ∀ k, SmoothAt n (fun z : X × Param K => f z.1 z.2) (x, k)) :
    SmoothAt n (fun y => toContinuousMap (f y)) x :=
  SmoothWithin.curry_toContinuousMap (mem_univ _) (by rw [univ_prod_univ]; exact h)

theorem SmoothWithin.curry_C {f : X → C(K,F)} (hx : x ∈ s)
    (h : ∀ k, SmoothWithin n (fun z : X × Param K => f z.1 z.2) (s ×ˢ univ) (x, k)) :
    SmoothWithin n f s x := by
  simpa only [toContinuousMap_coe] using SmoothWithin.curry_toContinuousMap (f := fun y => f y) hx h

theorem SmoothAt.curry_C {f : X → C(K,F)}
    (h : ∀ k, SmoothAt n (fun z : X × Param K => f z.1 z.2) (x, k)) :
    SmoothAt n f x :=
  SmoothWithin.curry_C (mem_univ _) (by rw [univ_prod_univ]; exact h)

end Curry

section Eval

variable [CompactSpace K] [FiniteDimensional ℝ (ambient X)] {f : X → C(K,F)}

theorem SmoothWithin.eval_C (hf : SmoothWithin n f s x) {k : X → K}
    (hk : SmoothWithin n (Y := Param K) k s x) :
    SmoothWithin n (fun y => f y (k y)) s x := by
  rw [smoothWithin_into_norm_iff] at hf ⊢
  filter_upwards [hf, hk.test] with y hfy hky m hm
  obtain ⟨g, hg, he⟩ := hfy m hm
  obtain ⟨l, hl, he'⟩ := hky.parameter_map
  refine ⟨_, hg.eval_C (k := l) hl, ?_⟩
  filter_upwards [he, he'] with z hz hz'
  rw [hz, hz']
  rfl

theorem SmoothWithin.uncurry_C (hf : SmoothWithin n f s x) (k : K) :
    SmoothWithin n (fun z : X × Param K => f z.1 z.2) (s ×ˢ univ) (x,k) := by
  let t : Set (X × Param K) := insert (x,k) (s ×ˢ univ)
  have hp (z : X × Param K) :
      Tendsto Prod.fst (𝓝[t] z) (𝓝[insert x s] z.1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      continuousAt_fst.continuousWithinAt (eventually_mem_nhdsWithin.mono ?_)
    rintro _ (rfl | hz)
    · exact mem_insert ..
    · exact mem_insert_of_mem _ hz.1
  rw [smoothWithin_into_norm_iff] at hf ⊢
  filter_upwards [(hp (x,k)).eventually hf] with z hz m hm
  obtain ⟨g, hg, he⟩ := hz m hm
  have ha : Parametric m (fun _ a => a.1) ((parameter z.1, z.2) : parameters X × K)
      (embedding z.1 z.1, embedding z.2 z.2) := Parametric.of_contDiff contDiff_fst
  refine ⟨_, (hg.uncurry_C z.2).comp (f := fun _ a => a.1) ha, ?_⟩
  filter_upwards [(hp z).eventually he] with w hw
  exact congrArg (fun g : C(K,F) => g w.2) hw

theorem SmoothAt.eval_C (hf : SmoothAt n f x) {k : X → K}
    (hk : SmoothAt n (Y := Param K) k x) :
    SmoothAt n (fun y => f y (k y)) x :=
  SmoothWithin.eval_C hf hk

theorem SmoothAt.uncurry_C (hf : SmoothAt n f x) (k : K) :
    SmoothAt n (fun z : X × Param K => f z.1 z.2) (x,k) := by
  simpa only [SmoothAt, univ_prod_univ] using SmoothWithin.uncurry_C hf k

end Eval

end Yamabe.Manifolds

end

end OAI
