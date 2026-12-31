module

public import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Exact transversals

A large plaque admits an exact disjoint presentation by tubes (including boundaries).
The masks can be taken as small as needed, the level is fixed, and finiteness holds for
a small plaque (local finiteness for a large plaque). Calibration now becomes counting
total area of footprints times the volume of the level subgroup.

These are the single-space results. See also `GeoTransversalPi` for the product version
requiring *rectangular* masks, which incurs an error.
-/

@[expose] public section

open MeasureTheory Set Filter Topology MulOpposite
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.Plaque.Geo

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D]
variable [Group H] [TopologicalSpace H]
  {G : Geo J D H} {K : Subgroup J} (ok : G.OK)


/-- A large plaque at level `K`. -/
structure Stable (G : Geo J D H) (K : Subgroup J) (s : Set D) : Prop extends G.Large s where
  fixed : Plaques.Fixed K s

namespace Stable

omit [Group H] [TopologicalSpace H]
variable {s t : Set D}

lemma compl (hs : G.Stable K s) : G.Stable K sᶜ :=
  ⟨hs.1.compl, fun _ hj => congrArg (·ᶜ) (hs.2 _ hj)⟩

lemma union (hs : G.Stable K s) (ht : G.Stable K t) : G.Stable K (s ∪ t) :=
  ⟨hs.1.union ht.1, fun _ hj => by rw [preimage_union, hs.2 _ hj, ht.2 _ hj]⟩

lemma inter (hs : G.Stable K s) (ht : G.Stable K t) : G.Stable K (s ∩ t) := by
  simpa using (hs.compl.union ht.compl).compl

lemma sdiff (hs : G.Stable K s) (ht : G.Stable K t) : G.Stable K (s \ t) :=
  hs.inter ht.compl

lemma empty : G.Stable K ∅ := ⟨.empty,fun _ _ => rfl⟩

lemma sup {ι : Type*} (t : Finset ι) {f : ι → Set D}
    (h : ∀ i ∈ t, G.Stable K (f i)) : G.Stable K (t.sup f) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact .empty
  | insert a t _ ih =>
      rw [Finset.sup_insert]
      exact union (h _ (by simp)) (ih fun i hi => h _ (by simp [hi]))

end Stable

variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]
  [Nonempty D]

set_option linter.unusedSectionVars false

namespace OK

open Topology.Langlands

include ok
variable {s : Set D}

lemma stable_tube (hK : IsCO K) (a : G.Foot) : G.Stable K (a.tube K) :=
  ⟨(ok.small_tube hK a).1, ok.fixed_tube a K⟩

lemma countable_tubes (hK : IsCO K) (hs : G.Large s) (fix : Plaques.Fixed K s)
    (U : D → Set H) (hU : ∀ d, U d ∈ 𝓝 (1:H)) :
    ∃ a : ℕ → G.Foot,
      (∀ n, (a n).Reads K) ∧
      (∀ n, closure ((a n).mask : Set H) ⊆ U (a n).base) ∧
      Pairwise (fun m n => Disjoint ((a m).tube K) ((a n).tube K)) ∧
      LocallyFinite (fun n => (a n).tube K) ∧
      ⋃ n, (a n).tube K = s := by
  choose m hm hr hn using fun d => ok.nhds_reads hK d (hU d)
  let w (d) : G.Foot := ⟨d,m d⟩
  obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover
    (fun d => interior ((w d).tube K)) (fun _ => isOpen_interior)
    (fun d _ => mem_iUnion.mpr ⟨d,mem_interior_iff_mem_nhds.mpr (hn d)⟩)
  let t n := (w (f n)).tube K
  have all : ⋃ n, t n = univ :=
    univ_subset_iff.mp (hf.trans (iUnion_mono fun _ => interior_subset))
  have lf : LocallyFinite (disjointed t) := by
    intro d
    obtain ⟨n,h⟩ := mem_iUnion.mp (hf (mem_univ d))
    refine ⟨_,mem_interior_iff_mem_nhds.mp h,(finite_Iic n).subset ?_⟩
    rintro j ⟨x,hj,hx⟩
    by_contra! l
    rw [disjointed_eq_inter_compl] at hj
    exact mem_iInter₂.mp hj.2 n (lt_of_not_ge l) hx
  have step n : ∃ a : G.Foot, a.Reads K ∧ closure (a.mask : Set H) ⊆ U a.base ∧
      a.tube K = disjointed t n ∩ s := by
    have h : G.Stable K (((Finset.Iio n).sup t)ᶜ ∩ s) :=
      (Stable.sup _ (fun _ _ => ok.stable_tube hK _)).compl.inter ⟨hs,fix⟩
    obtain ⟨m',le,_,eq⟩ := ok.cut_tube hK h.1 h.fixed (w (f n))
    exact ⟨⟨_,m'⟩,
      InjOn.mono (Set.prod_mono (closure_mono le) Subset.rfl) (hr _),
      (closure_mono le).trans (hm _), eq.trans (inter_assoc ..).symm⟩
  choose a ar am ae using step
  refine ⟨a,ar,am,?_,lf.subset (fun n => ?_),?_⟩
  · intro i j h
    rw [ae, ae]
    exact (disjoint_disjointed t h).mono inter_subset_left inter_subset_left
  · exact (ae n).subset.trans inter_subset_left
  · simp_rw [ae]
    rw [← iUnion_inter, iUnion_disjointed, all, univ_inter]

lemma union_area (hK : IsCO K) {ι : Type*} [Fintype ι] (a : ι → G.Foot)
    (hr : ∀ i, (a i).Reads K)
    (hd : Pairwise (fun i j => Disjoint ((a i).tube K) ((a j).tube K))) :
    ∑ i, (a i).area = G.μ.real (⋃ i, (a i).tube K) / G.vol.real K := by
  let := ok.prob
  rw [eq_div_iff (ok.vol_pos hK).ne', Finset.sum_mul,
    measureReal_iUnion_fintype hd (fun _ => (ok.small_tube hK _).measurableSet)]
  exact Finset.sum_congr rfl fun i _ => (ok.tube_eq hK (hr i)).symm

lemma finite_tubes (hK : IsCO K) (hs : G.Small s) (fix : Plaques.Fixed K s)
    (U : D → Set H) (hU : ∀ d, U d ∈ 𝓝 (1:H)) :
    ∃ N, ∃ a : Fin N → G.Foot,
      (∀ n, (a n).Reads K) ∧
      (∀ n, closure ((a n).mask : Set H) ⊆ U (a n).base) ∧
      Pairwise (fun m n => Disjoint ((a m).tube K) ((a n).tube K)) ∧
      (⋃ n, (a n).tube K) = s ∧
      ∑ n, (a n).area = G.μ.real s / G.vol.real K := by
  obtain ⟨a,r,h,d,l,e⟩ := ok.countable_tubes hK hs.1 fix U hU
  obtain ⟨N,b⟩ := (l.finite_nonempty_inter_compact hs.2).bddAbove
  have eq : (⋃ n : Fin (N+1), (a n).tube K) = s := by
    apply Subset.antisymm
    · exact iUnion_subset fun n => (subset_iUnion _ n.val).trans e.subset
    · intro x hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp (e.symm.subset hx)
      have le : n ≤ N := b ⟨x,hn,subset_closure hx⟩
      exact mem_iUnion.mpr ⟨⟨n,Nat.lt_succ_of_le le⟩,hn⟩
  have dj : Pairwise (fun i j : Fin (N+1) => Disjoint ((a i).tube K) ((a j).tube K)) :=
    fun _ _ h => d (Fin.val_injective.ne h)
  refine ⟨N+1, _, fun i => r i.val,fun i => h i.val,dj,eq,?_⟩
  rw [← eq]
  exact ok.union_area hK _ (fun i => r i.val) dj

end OK
end OAI.NumberTheory.Langlands.Plaque.Geo
