module

public import OAI.Yamabe.Cohomology.Presheaf
public import OAI.Yamabe.Cohomology.CohomologyAlgebra
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.EMetricSpace.Paracompact

namespace OAI

/-!
# The Alexander–Spanier complex of sheaves

Basic gluing on a metrizable space, on an arbitrary union of opens:
`A.patch` assumes everything represented by global cochains.
Sections over opens also form a flabby sheaf `A.presheaf`.
-/

noncomputable section

namespace Yamabe.Cohomology.AlexanderSpanier

open Set Filter Topology

open TopologicalSpace

namespace cochainComplex

variable {X : Type*} [TopologicalSpace X]

private theorem patch_global [MetrizableSpace X] {ι : Type*} (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) (a : ι → cochainComplex X)
    (h : ∀ i j x, x ∈ U i → x ∈ U j → GermEq x (a i) (a j)) :
    ∃ b : cochainComplex X, ∀ i x, x ∈ U i → GermEq x b (a i) := by
  let := TopologicalSpace.metrizableSpaceMetric X
  choose idx hidx using hcov
  choose V hV hVsub using
    fun x => (hasBasis_opens_closure x).mem_iff.mp ((ho _).mem_nhds (hidx x))
  obtain ⟨W,hWo,hWcov,hWfin,hWsub⟩ :=
    precise_refinement V (fun x => (hV x).2) (iUnion_eq_univ_iff.mpr fun x => ⟨x,(hV x).1⟩)
  choose tag htag using iUnion_eq_univ_iff.mp hWcov
  let r : TupleCochain X := ⟨fun y => (representative (a (idx (tag y)))).run y⟩
  refine ⟨of r, fun i x hx => ?_⟩
  rw [← of_rep (a i), GermEq.of_iff]
  obtain ⟨s,hs,hfin⟩ := hWfin x
  let J := {j | (W j ∩ s).Nonempty}
  have hlocal (j : X) : ∃ t ∈ 𝓝 x, ∀ y ∈ t ∩ W j, ∀ l : List X, (∀ z ∈ l, z ∈ t) →
      (representative (a (idx j))).run y l = (representative (a i)).run y l := by
    by_cases hj : x ∈ closure (W j)
    · have hj' := hVsub j (closure_mono (hWsub j) hj)
      obtain ⟨t,ht,ha⟩ : TupleCochain.GermEq x (representative (a (idx j))) (representative (a i)) :=
        GermEq.of_iff.mp (by simpa only [of_rep] using h (idx j) i x hj' hx)
      exact ⟨_,ht,fun y hy => TupleCochain.agrees_iff.mp ha y hy.1⟩
    · exact ⟨_, isClosed_closure.isOpen_compl.mem_nhds hj,
        fun _ hy => (hy.1 (subset_closure hy.2)).elim⟩
  choose t ht ht' using hlocal
  have hvt : (⋂ j ∈ J, t j) ∈ 𝓝 x := (biInter_mem hfin).mpr fun j _ => ht j
  refine ⟨_, inter_mem hs hvt, TupleCochain.agrees_iff.mpr ?_⟩
  intro y hy l hl
  have hj : tag y ∈ J := ⟨y,htag y,hy.1⟩
  have sub : s ∩ (⋂ j ∈ J, t j) ⊆ t (tag y) :=
    inter_subset_right.trans (iInter₂_subset (tag y) hj)
  exact ht' (tag y) y ⟨sub hy,htag y⟩ l (fun z hz => sub (hl z hz))

public section

/-- Patch agreement of cochains over opens. No covering hypothesis needed. -/
theorem patch [MetrizableSpace X] {ι : Type*} (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (a : ι → cochainComplex X) (h : ∀ i j x, x ∈ U i → x ∈ U j → GermEq x (a i) (a j)) :
    ∃ b : cochainComplex X, ∀ i x, x ∈ U i → GermEq x b (a i) := by
  let Y := ⋃ i, U i
  let f : C(Y,X) := ⟨_,continuous_subtype_val⟩
  have hf : IsOpenMap f := (isOpen_iUnion ho).isOpenMap_subtype_val
  obtain ⟨c,hc⟩ := patch_global (fun i => f ⁻¹' U i) (fun i => (ho i).preimage f.continuous)
    (fun x => show ∃ i, x.val ∈ U i from mem_iUnion.mp x.property) (fun i => pull f (a i))
    (fun i j x h1 h2 => GermEq.pull (h i j _ h1 h2))
  obtain ⟨b,rfl⟩ := pull_surjective f Subtype.val_injective c
  refine ⟨b,fun i x hx => ?_⟩
  let z : Y := ⟨x,mem_iUnion_of_mem i hx⟩
  exact (GermEq.pull_iff hf z).mp (hc i z hx)

/-- Patch clutches of cochains over opens, preserving a homogeneous degree. -/
theorem patch_is [MetrizableSpace X] {ι : Type*} (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (a : ι → cochainComplex X) (h : ∀ i j x, x ∈ U i → x ∈ U j → GermEq x (a i) (a j))
    {n : ℤ} (ha : ∀ i, (cochainComplex X).HasDegree n (a i)) :
    ∃ b : cochainComplex X, (cochainComplex X).HasDegree n b ∧ ∀ i x, x ∈ U i → GermEq x b (a i) := by
  obtain ⟨b,hb⟩ := patch U ho a h
  exact ⟨_, (cochainComplex X).hasDegree_p n b, fun i x hx => by simpa only [(ha i).eq] using (hb i x hx).p n⟩

@[expose] def inc (U : Opens X) : C(U,X) := ⟨_,continuous_subtype_val⟩

@[expose] def incl {U V : Opens X} (e : V ≤ U) : C(V,U) :=
  ⟨_,continuous_inclusion e⟩

@[expose] def presheaf (X : Type*) [TopologicalSpace X] : Presheaf X where
  sections U := cochainComplex U
  res e := pullbackHom (incl e)
  self _ a := pull_id a
  trans _ _ a := (pull_comp _ _ a).symm

@[expose] def res (U : Opens X) : RationalComplex.Hom (cochainComplex X) ((presheaf X) U) := pullbackHom (inc U)

theorem res_self_surjective (U : Opens X) : Function.Surjective (res U) :=
  pull_surjective _ Subtype.val_injective

theorem res_self_eq {U : Opens X} {a b : cochainComplex X} :
    res U a = res U b ↔ ∀ x ∈ U, GermEq x a b := by
  change pull (inc U) a = pull (inc U) b ↔ _
  rw [pull_eq U.isOpen.isOpenMap_subtype_val]
  exact ⟨fun h x hx => h ⟨x,hx⟩, fun h x => h x x.property⟩

theorem res_nested {U V : Opens X} (e : V ≤ U) (a : cochainComplex X) :
    (presheaf X).res e (res U a) = res V a :=
  (pull_comp (inc U) (incl e) a).symm

theorem presheaf_flabby (X : Type*) [TopologicalSpace X] [MetrizableSpace X] :
    (presheaf X).Flabby where
  surj {U V} e a := by
    obtain ⟨b,rfl⟩ := res_self_surjective V a
    exact ⟨_,res_nested e b⟩
  ext {U} a b h := by
    obtain ⟨a,rfl⟩ := res_self_surjective U a
    obtain ⟨b,rfl⟩ := res_self_surjective U b
    apply res_self_eq.mpr
    intro x hx
    obtain ⟨V,hxV,e,hab⟩ := h x hx
    rw [res_nested,res_nested,res_self_eq] at hab
    exact hab _ hxV
  glue {U} V _ e a h := by
    choose b hb using fun x => res_self_surjective (V x) (a x)
    have compat (x y : U) (z : X) (hx : z ∈ V x) (hy : z ∈ V y) :
        GermEq z (b x) (b y) := by
      have hxy := h x y
      rw [← hb, ← hb, res_nested, res_nested, res_self_eq] at hxy
      exact hxy _ ⟨hx,hy⟩
    obtain ⟨c,hc⟩ := patch _ (fun x => (V x).isOpen) b compat
    exact ⟨res U c,fun x => by rw [res_nested,← hb,res_self_eq]; exact hc x⟩

theorem presheaf_safe (X : Type*) [TopologicalSpace X] : (presheaf X).BoundedBelow :=
  ⟨0, fun _ => H.Z_negative⟩

end

end cochainComplex

end Yamabe.Cohomology.AlexanderSpanier

end

end OAI
