module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Topological hypotheses for Betti cohomology

`BettiRegular`: regularity for sheaf comparison, as for e.g.
semialgebraic spaces. Not the separation axiom.

`MVFinite`: finite type for cohomology by open Mayer-Vietoris, also
available via semialgebraic triangulation.

Both are plain props (not classes).
-/

@[expose] public section

open Topology TopologicalSpace Set

namespace OAI.NumberTheory.Transcendence.Betti

/-- A space regular for comparison: metrizable and strongly locally
contractible. -/
structure BettiRegular (X : Type) [TopologicalSpace X] : Prop where
  metrizable : MetrizableSpace X
  slc : StronglyLocallyContractibleSpace X

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

namespace BettiRegular

lemma t2 (h : BettiRegular X) : T2Space X := by
  have := h.metrizable; infer_instance

lemma prod (h : BettiRegular X) (g : BettiRegular Y) : BettiRegular (X × Y) := by
  cases h; cases g; constructor <;> infer_instance

lemma of_isOpenEmbedding (h : BettiRegular Y) {f : X → Y} (hf : IsOpenEmbedding f) :
    BettiRegular X := by
  cases h
  exact ⟨hf.isEmbedding.metrizableSpace, hf.stronglyLocallyContractibleSpace⟩

lemma homeomorph (h : BettiRegular X) (e : X ≃ₜ Y) : BettiRegular Y :=
  h.of_isOpenEmbedding e.symm.isOpenEmbedding

lemma isOpen (h : BettiRegular X) {s : Set X} (hs : IsOpen s) : BettiRegular s :=
  h.of_isOpenEmbedding hs.isOpenEmbedding_subtypeVal

lemma of_basis [MetrizableSpace X]
    (h : ∀ x : X, ∀ s ∈ 𝓝 x, ∃ t ∈ 𝓝 x, t ⊆ s ∧ ContractibleSpace (t : Set X)) :
    BettiRegular X := by
  refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
  rw [Filter.hasBasis_self]
  intro s hs
  obtain ⟨t, ht, hts, ct⟩ := h x s hs
  exact ⟨t, ht, ct, hts⟩

lemma discrete [DiscreteTopology X] : BettiRegular X :=
  of_basis fun x s hs =>
    ⟨{x}, by simp [nhds_discrete], singleton_subset_iff.mpr (mem_of_mem_nhds hs), inferInstance⟩

lemma of_local [MetrizableSpace X]
    (h : ∀ x : X, ∃ s : Set X, IsOpen s ∧ x ∈ s ∧ BettiRegular s) :
    BettiRegular X := by
  apply of_basis
  intro x t ht
  obtain ⟨s, hs, hx, ⟨_, _⟩⟩ := h x
  let y : s := ⟨x, hx⟩
  obtain ⟨u, ⟨hu, cu⟩, ht⟩ := (contractible_basis y).mem_iff.mp
    (continuous_subtype_val.continuousAt.preimage_mem_nhds ht)
  exact ⟨_, hs.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hu,
    image_subset_iff.mpr ht,
    (IsEmbedding.subtypeVal.homeomorphImage u).contractibleSpace_iff.mp cu⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma convex {s : Set E} (h : Convex ℝ s) : BettiRegular s := by
  apply of_basis
  intro x t ht
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_ball.mem_iff.mp ht
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds _ hr, hrt, ?_⟩
  apply (IsEmbedding.subtypeVal.homeomorphImage _).contractibleSpace_iff.mpr
  change ContractibleSpace ↑((Subtype.val : s → E) '' (Subtype.val ⁻¹' Metric.ball x.val r))
  rw [Subtype.image_preimage_coe]
  exact (h.inter (convex_ball _ _)).contractibleSpace ⟨_, x.property, Metric.mem_ball_self hr⟩

lemma normed : BettiRegular E :=
  (convex convex_univ).homeomorph (Homeomorph.Set.univ E)

end BettiRegular

/-- Finite type by Mayer-Vietoris. -/
inductive MVFinite : (X : Type) → [TopologicalSpace X] → Prop
  | empty {X : Type} [TopologicalSpace X] [IsEmpty X] : MVFinite X
  | unit : MVFinite Unit
  | homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (h : MVFinite X) (e : ContinuousMap.HomotopyEquiv X Y) : MVFinite Y
  | cover {X : Type} [TopologicalSpace X] {s t : Set X}
      (hs : IsOpen s) (ht : IsOpen t) (st : s ∪ t = univ)
      (fs : MVFinite s) (ft : MVFinite t) (fst : MVFinite ↑(s ∩ t)) : MVFinite X

variable (Y) in
def prodSubset (s : Set X) : s × Y ≃ₜ ↑((Prod.fst : X × Y → X) ⁻¹' s) where
  toFun p := ⟨(p.1, p.2), p.1.property⟩
  invFun p := (⟨p.val.1, p.property⟩, p.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

namespace MVFinite

lemma homeomorph (h : MVFinite X) (e : X ≃ₜ Y) : MVFinite Y :=
  h.homotopyEquiv e.toHomotopyEquiv

lemma contractible [ContractibleSpace X] : MVFinite X := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact unit.homotopyEquiv e.symm

lemma convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (h : Convex ℝ s) : MVFinite s := by
  rcases s.eq_empty_or_nonempty with rfl|hn
  · exact empty
  · have := h.contractibleSpace hn
    exact contractible

lemma prod (h : MVFinite X) (g : MVFinite Y) : MVFinite (X × Y) := by
  induction h with
  | empty => exact empty
  | unit => exact g.homeomorph (Homeomorph.uniqueProd _ _).symm
  | homotopyEquiv _ e ih => exact ih.homotopyEquiv (e.prodCongr (.refl Y))
  | cover hs ht st _ _ _ fs ft fst =>
    refine cover (hs.preimage continuous_fst) (ht.preimage continuous_fst)
      (by rw [← preimage_union, st]; rfl)
      (fs.homeomorph (prodSubset Y _)) (ft.homeomorph (prodSubset Y _)) ?_
    rw [← preimage_inter]
    exact fst.homeomorph (prodSubset Y _)

lemma preimage {f : Y → X} (hf : IsEmbedding f) {s : Set X}
    (hs : s ⊆ range f) (h : MVFinite s) : MVFinite ↑(f ⁻¹' s) :=
  h.homeomorph (hf.homeomorphOfSubsetRange hs).symm

lemma sub_preimage {t s : Set X} (hst : s ⊆ t) (h : MVFinite s) :
    MVFinite ↑((Subtype.val : t → X) ⁻¹' s) :=
  h.preimage IsEmbedding.subtypeVal (by simpa using hst)

lemma union {s t : Set X} (hs : IsOpen s) (ht : IsOpen t)
    (fs : MVFinite s) (ft : MVFinite t) (fst : MVFinite ↑(s ∩ t)) :
    MVFinite ↑(s ∪ t) := by
  refine cover (hs.preimage continuous_subtype_val) (ht.preimage continuous_subtype_val)
    (by rw [← preimage_union]; exact eq_univ_of_forall fun x => x.property)
    (fs.sub_preimage subset_union_left) (ft.sub_preimage subset_union_right) ?_
  rw [← preimage_inter]
  exact fst.sub_preimage (inter_subset_left.trans subset_union_left)

end MVFinite

section Glue

variable {ι : Type*}

/-- Glue a property known for intersections, using binary gluing. -/
lemma glue_finite {α : Type*} (P : Set α → Prop) (empty : P ∅)
    (glue : ∀ s t, P s → P t → P (s ∩ t) → P (s ∪ t))
    (U : ι → Set α)
    (basis : ∀ I : Finset ι, I.Nonempty → P (⋂ i ∈ I, U i))
    (I : Finset ι) : P (⋃ i ∈ I, U i) := by
  classical
  suffices ∀ J : Finset ι, P ((⋃ i ∈ I, U i) ∩ ⋂ j ∈ J, U j) by
    simpa using this ∅
  induction I using Finset.induction_on with
  | empty => simp [empty]
  | @insert i I _ ih =>
    intro J
    have eq : (⋂ j ∈ insert i J, U j) = U i ∩ ⋂ j ∈ J, U j := by simp
    have eq' : (⋃ k ∈ insert i I, U k) = U i ∪ ⋃ k ∈ I, U k := by simp
    rw [eq', union_inter_distrib_right]
    apply glue
    · rw [← eq]; exact basis _ (by simp)
    · exact ih _
    · have := ih (insert i J)
      rw [eq] at this
      simpa [inter_assoc, inter_left_comm, inter_comm] using this

lemma MVFinite.iUnion [Finite ι] (U : ι → Set X) (op : ∀ i, IsOpen (U i))
    (h : ∀ I : Finset ι, I.Nonempty → MVFinite ↑(⋂ i ∈ I, U i)) :
    MVFinite ↑(⋃ i, U i) := by
  let := Fintype.ofFinite ι
  have g := glue_finite (fun s : Set X => IsOpen s ∧ MVFinite s)
    ⟨isOpen_empty, .empty⟩
    (fun _ _ hs ht h => ⟨hs.1.union ht.1, .union hs.1 ht.1 hs.2 ht.2 h.2⟩)
    U (fun I hI => ⟨isOpen_biInter_finset (fun _ _ => op _), h I hI⟩)
    Finset.univ
  have he : (⋃ i ∈ Finset.univ, U i) = ⋃ i, U i := by simp
  rw [← he]
  exact g.2

lemma MVFinite.of_cover [Finite ι] (U : ι → Set X) (op : ∀ i, IsOpen (U i))
    (cov : ∀ x, ∃ i, x ∈ U i)
    (h : ∀ I : Finset ι, I.Nonempty → MVFinite ↑(⋂ i ∈ I, U i)) :
    MVFinite X := by
  have he : (⋃ i, U i) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (cov x)
  have f := MVFinite.iUnion U op h
  rw [he] at f
  exact f.homeomorph (Homeomorph.Set.univ X)

lemma MVFinite.of_good_cover [Finite ι] (U : ι → Set X) (op : ∀ i, IsOpen (U i))
    (cov : ∀ x, ∃ i, x ∈ U i)
    (h : ∀ I : Finset ι, I.Nonempty → (⋂ i ∈ I, U i).Nonempty →
      ContractibleSpace ↑(⋂ i ∈ I, U i)) :
    MVFinite X := by
  apply MVFinite.of_cover U op cov
  intro I hI
  rcases (⋂ i ∈ I, U i).eq_empty_or_nonempty with e|hne
  · rw [e]
    exact .empty
  · have := h I hI hne
    exact .contractible

lemma MVFinite.discrete [DiscreteTopology X] [Finite X] : MVFinite X := by
  apply MVFinite.of_good_cover (fun x => {x})
    (fun _ => isOpen_discrete _) (fun x => ⟨x, rfl⟩)
  rintro I ⟨x, hx⟩ ⟨y, hy⟩
  have hs : (⋂ i ∈ I, ({i} : Set X)) ⊆ {x} := biInter_subset_of_mem hx
  obtain rfl : y = x := hs hy
  rw [hs.antisymm (singleton_subset_iff.mpr hy)]
  infer_instance

end Glue
end OAI.NumberTheory.Transcendence.Betti
