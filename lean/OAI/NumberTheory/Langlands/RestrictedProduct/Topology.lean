module

public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Topology of restricted products

We give convergence criteria in terms of coordinatewise convergence plus uniform
integrality (eventual integrality for the **product filter** with the cofinite filter).
-/

@[expose] public section

open Filter Set Topology

namespace OAI.NumberTheory.Langlands.RestrictedProduct
open _root_.RestrictedProduct

variable {ι : Type*} {R : ι → Type*} {A : (i : ι) → Set (R i)}

variable [∀ i, TopologicalSpace (R i)]

local notation "P" => Πʳ i, [R i, A i]

section Convergence

variable {X : Type*} {l : Filter X} {f : X → RestrictedProduct R A cofinite} {a : RestrictedProduct R A cofinite}

/-- Sufficient condition for convergence, no openness hypotheses needed. -/
theorem tendsto (h : ∀ i, Tendsto (fun x => f x i) l (𝓝 (a i)))
    (hint : ∀ᶠ p : X × ι in l ×ˢ cofinite, f p.1 p.2 ∈ A p.2) :
    Tendsto f l (𝓝 a) := by
  classical
  obtain ⟨u, hu, s, hs, hus⟩ := mem_prod_iff.mp hint
  let t := s ∩ {i | a i ∈ A i}
  have ht : cofinite ≤ 𝓟 t := le_principal_iff.mpr (inter_mem hs a.property)
  let b : Πʳ i, [R i, A i]_[𝓟 t] := ⟨a, eventually_principal.mpr fun _ h => h.2⟩
  let g : X → Πʳ i, [R i, A i]_[𝓟 t] := fun x =>
    if hx : x ∈ u then
      ⟨f x, eventually_principal.mpr fun i hi => hus (a := (x, i)) ⟨hx, hi.1⟩⟩ else b
  have hg : Tendsto g l (𝓝 b) := by
    refine isEmbedding_coe_of_principal.tendsto_nhds_iff.mpr
      ((tendsto_pi_nhds.mpr h).congr' ?_)
    filter_upwards [hu] with x hx
    change (f x : ∀ i, R i) = g x
    unfold g
    erw [dite_eq_left hx]
    rfl
  refine (((RestrictedProduct.continuous_inclusion ht).tendsto b).comp hg).congr' ?_
  filter_upwards [hu] with x hx
  rw [Function.comp_apply]
  unfold g
  erw [dite_eq_left hx]
  rfl

theorem eventually_nhds_prod (hA : ∀ i, IsOpen (A i)) (a : P) :
    ∀ᶠ p : P × ι in 𝓝 a ×ˢ cofinite, p.1 p.2 ∈ A p.2 :=
  mem_prod_iff.mpr ⟨{x | ∀ i, a i ∈ A i → x i ∈ A i},
    (isOpen_forall_imp_mem hA).mem_nhds (fun _ h => h),
    _, a.property, fun _ h => h.1 _ h.2⟩

theorem eventually_prod (hA : ∀ i, IsOpen (A i)) (h : Tendsto f l (𝓝 a)) :
    ∀ᶠ p : X × ι in l ×ˢ cofinite, f p.1 p.2 ∈ A p.2 :=
  (h.prodMap tendsto_id).eventually (eventually_nhds_prod hA a)

theorem tendsto_iff (hA : ∀ i, IsOpen (A i)) :
    Tendsto f l (𝓝 a) ↔
      (∀ i, Tendsto (fun x => f x i) l (𝓝 (a i))) ∧
      (∀ᶠ p : X × ι in l ×ˢ cofinite, f p.1 p.2 ∈ A p.2) :=
  ⟨fun h => ⟨fun i => ((continuous_eval i).tendsto a).comp h, eventually_prod hA h⟩,
    fun h => tendsto h.1 h.2⟩

end Convergence

/-- Neighborhoods contain boxes. -/
theorem exists_box (hA : ∀ i, IsOpen (A i)) {a : P} {U : Set P} (hU : U ∈ 𝓝 a) :
    ∃ V : ∀ i, Set (R i), (∀ i, IsOpen (V i)) ∧ (∀ i, a i ∈ V i) ∧
      (∀ᶠ i in cofinite, V i = A i) ∧ {x : P | ∀ i, x i ∈ V i} ⊆ U := by
  classical
  let s := {i | a i ∈ A i}
  let b : Πʳ i, [R i, A i]_[𝓟 s] := ⟨a, eventually_principal.mpr fun _ h => h⟩
  have hs : cofinite ≤ 𝓟 s := le_principal_iff.mpr a.property
  have hb : RestrictedProduct.inclusion R A hs ⁻¹' U ∈ 𝓝 b := ((RestrictedProduct.continuous_inclusion hs).tendsto b) hU
  rw [isEmbedding_coe_of_principal.nhds_eq_comap, mem_comap] at hb
  obtain ⟨W, hW, subW⟩ := hb
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨I, hI, V, hV, subV⟩ := hW
  refine ⟨fun i =>
    (if i ∈ s then A i else univ) ∩ (if i ∈ I then interior (V i) else univ), ?_, ?_, ?_, ?_⟩
  · intro i
    apply IsOpen.inter <;> split
    · exact hA _
    · exact isOpen_univ
    · exact isOpen_interior
    · exact isOpen_univ
  · intro i
    exact ⟨by split; assumption; trivial,
      by split; exact mem_interior_iff_mem_nhds.mpr (hV _); trivial⟩
  · filter_upwards [le_principal_iff.mp hs, hI.compl_mem_cofinite] with i hi hi'
    rw [ite_eq_left hi, ite_eq_right hi', inter_univ]
  · intro x hx
    let y : Πʳ i, [R i, A i]_[𝓟 s] :=
      ⟨x, eventually_principal.mpr fun i hi => by simpa [hi] using (hx i).1⟩
    have hy : (y : ∀ i, R i) ∈ I.pi V :=
      fun i hi => interior_subset (by simpa [hi] using! (hx i).2)
    exact subW (a := y) (subV hy)

/-- Boxes are open. -/
theorem isOpen_box (hA : ∀ i, IsOpen (A i)) {V : ∀ i, Set (R i)}
    (hV : ∀ i, IsOpen (V i)) (hVA : ∀ᶠ i in cofinite, V i = A i) :
    IsOpen {x : P | ∀ i, x i ∈ V i} := by
  let I := {i | V i = A i}
  have hI : Iᶜ.Finite := hVA
  have e : {x : P | ∀ i, x i ∈ V i} =
      {x : P | ∀ i ∈ I, x i ∈ A i} ∩ ⋂ i ∈ Iᶜ, {x : P | x i ∈ V i} := by
    ext x
    simp only [mem_ofPred, mem_inter_iff, mem_iInter]
    constructor
    · exact fun h => ⟨fun i hi => (show V i = A i from hi) ▸ h i, fun i _ => h i⟩
    · rintro ⟨h, h'⟩ i
      by_cases hi : V i = A i
      · exact hi.symm ▸ h i hi
      · exact h' i hi
  rw [e]
  exact (isOpen_forall_imp_mem hA).inter (hI.isOpen_biInter fun i _ =>
    (hV _).preimage (continuous_eval i))

/-- A compact lies in one stage of the restricted product. -/
theorem eventually_forall_mem_of_isCompact (hA : ∀ i, IsOpen (A i))
    {K : Set P} (hK : IsCompact K) :
    ∀ᶠ i in cofinite, ∀ x ∈ K, x i ∈ A i := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ h h' => h'.mono (fun _ hi x hx => hi x (h hx))
  · intro _ _ h h'
    filter_upwards [h, h'] with _ h h' x hx
    exact hx.elim (h x) (h' x)
  · intro x _
    obtain ⟨U, hU, s, hs, h⟩ := mem_prod_iff.mp (eventually_nhds_prod hA x)
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU,
      mem_of_superset hs fun i hi y hy => h (a := (y,i)) ⟨hy, hi⟩⟩

/-- Boxes as embedded products. -/
def boxMap {V : ∀ i, Set (R i)} (h : ∀ᶠ i in cofinite, V i ⊆ A i) (x : Π i, V i) : P :=
  ⟨fun i => x i, h.mono (fun i hi => hi (x i).2)⟩

omit [∀ i, TopologicalSpace (R i)] in
@[simp] theorem boxMap_apply {V : ∀ i, Set (R i)} (h : ∀ᶠ i in cofinite, V i ⊆ A i)
    (x : Π i, V i) (i : ι) : boxMap h x i = (x i : R i) := rfl

omit [∀ i, TopologicalSpace (R i)] in
theorem range_boxMap {V : ∀ i, Set (R i)} (h : ∀ᶠ i in cofinite, V i ⊆ A i) :
    range (boxMap h) = {x | ∀ i, x i ∈ V i} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ i
    exact (y i).2
  · exact fun hx => ⟨fun i => ⟨_, hx i⟩, rfl⟩

theorem isEmbedding_boxMap {V : ∀ i, Set (R i)} (h : ∀ᶠ i in cofinite, V i ⊆ A i) :
    IsEmbedding (boxMap h) := by
  refine .of_comp ?_ continuous_coe ?_
  · apply continuous_iff_continuousAt.mpr
    intro x
    refine tendsto (fun i => (continuous_subtype_val.comp (continuous_apply i)).tendsto x) ?_
    exact (tendsto_snd.eventually h).mono (fun p hp => hp (p.1 p.2).2)
  · exact IsEmbedding.piMap (fun _ => IsEmbedding.subtypeVal)

theorem isCompact_box {V : ∀ i, Set (R i)} (hc : ∀ i, IsCompact (V i))
    (h : ∀ᶠ i in cofinite, V i ⊆ A i) :
    IsCompact {x : P | ∀ i, x i ∈ V i} := by
  have : ∀ i, CompactSpace (V i) := fun i => isCompact_iff_compactSpace.mp (hc i)
  rw [← range_boxMap h]
  exact isCompact_range (isEmbedding_boxMap h).continuous

section SecondCountable

open TopologicalSpace
variable [Countable ι] [∀ i, SecondCountableTopology (R i)]

instance (S : Set ι) : SecondCountableTopology (RestrictedProduct R A (𝓟 S)) :=
  isEmbedding_coe_of_principal.secondCountableTopology

theorem secondCountableTopology (hA : ∀ i, IsOpen (A i)) : SecondCountableTopology P := by
  have hs (s : Finset ι) : cofinite ≤ 𝓟 (s : Set ι)ᶜ :=
    le_principal_iff.mpr s.finite_toSet.compl_mem_cofinite
  have e (s) := isOpenEmbedding_inclusion_principal hA (hs s)
  have (s : Finset ι) : SecondCountableTopology (range (RestrictedProduct.inclusion R A (hs s))) :=
    (e s).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (fun s => (e s).isOpen_range)
  refine eq_univ_of_forall (fun x => ?_)
  have hx := mem_cofinite.mp x.eventually
  apply mem_iUnion.mpr
  refine ⟨hx.toFinset, ?_⟩
  rw [RestrictedProduct.range_inclusion]
  simp

instance [h : Fact (∀ i, IsOpen (A i))] : SecondCountableTopology P :=
  secondCountableTopology h.out

end SecondCountable

end OAI.NumberTheory.Langlands.RestrictedProduct
