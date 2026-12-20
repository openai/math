module
public import OAI.NumberTheory.RankCircuits.LT.Base.Units

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

section
variable {I X : Type} [TopologicalSpace X] {Y : I → Type} [∀ i, TopologicalSpace (Y i)]

/-- A topology criterion for restricted products. -/
@[expose] def Rip (r : ∀ i, X → Y i) (C : ∀ i, Set (Y i)) : Prop :=
  ∀ {α : Type} {l : Filter α} {f : α → X} {x : X}, Tendsto f l (𝓝 x) ↔
    (∀ i, Tendsto (fun a => r i (f a)) l (𝓝 (r i x))) ∧
    ∀ᶠ ai : α × I in l ×ˢ cofinite, r ai.2 (f ai.1) ∈ C ai.2

namespace Rip

variable {r : ∀ i, X → Y i} {C : ∀ i, Set (Y i)} (h : Rip r C)
include h

lemma compact_late {s : Set X} (hs : IsCompact s) :
    ∀ᶠ i in cofinite, ∀ x ∈ s, r i x ∈ C i := by
  have hp : ∀ᶠ xi in 𝓝ˢ s ×ˢ cofinite, r xi.2 xi.1 ∈ C xi.2 :=
    hs.mem_nhdsSet_prod_of_forall (fun x _ => (h.mp (tendsto_id (x:=𝓝 x))).2)
  obtain ⟨u,hu,t,ht,hut⟩ := mem_prod_iff.mp hp
  exact mem_of_superset ht fun i hi x hx => hut (a:=(x,i)) ⟨subset_of_mem_nhdsSet hu hx,hi⟩

lemma late (x : X) : ∀ᶠ i in cofinite, r i x ∈ C i := by
  simpa using h.compact_late (isCompact_singleton (x:=x))

lemma box_mem {s : ∀ i, Set (Y i)} {x : X} (hs : ∀ i, s i ∈ 𝓝 (r i x))
    (he : ∀ᶠ i in cofinite, C i ⊆ s i) : {x | ∀ i, r i x ∈ s i} ∈ 𝓝 x := by
  obtain ⟨ht,hf⟩ := h.mp (tendsto_id (x:=𝓝 x))
  exact eventually_all_cofinite (l:=𝓝 x) (P:=fun x i => r i x ∈ s i)
    (fun i => ht i (hs i))
    ((hf.and (tendsto_snd.eventually he)).mono fun _ h => h.2 h.1)

lemma open_box (s : ∀ i, Set (Y i)) (hs : ∀ i, IsOpen (s i))
    (he : ∀ᶠ i in cofinite, C i ⊆ s i) : IsOpen {x | ∀ i, r i x ∈ s i} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => h.box_mem (fun i => (hs i).mem_nhds (hx i)) he

lemma refine_box {x : X} (hc : ∀ᶠ i in cofinite, IsOpen (C i)) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ u : ∀ i, Set (Y i),
      (∀ i, IsOpen (u i)) ∧ (∀ i, r i x ∈ u i) ∧
      (∀ᶠ i in cofinite, u i = C i) ∧ {x | ∀ i, r i x ∈ u i} ⊆ s := by
  let D := {i | IsOpen (C i) ∧ r i x ∈ C i}
  have hd : D ∈ cofinite := hc.and (h.late x)
  let t := {y : X | ∀ i ∈ D, r i y ∈ C i}
  let f (x : X) := fun i => r i x
  have hl : comap f (𝓝 (f x)) ⊓ 𝓟 t ≤ 𝓝 x := by
    rw [← tendsto_id']
    exact h.mpr ⟨tendsto_pi_nhds.mp (tendsto_comap.mono_left inf_le_left),
      mem_prod_iff.mpr ⟨t, mem_inf_of_right (mem_principal_self _), D, hd, fun _ hi => hi.1 _ hi.2⟩⟩
  obtain ⟨u,hu,hus⟩ := mem_comap.mp (mem_inf_principal.mp (hl hs))
  rw [nhds_pi, mem_pi] at hu
  obtain ⟨J,hj,a,ha,hau⟩ := hu
  refine ⟨fun i => (if i ∈ J then interior (a i) else Set.univ) ∩
    (if i ∈ D then C i else Set.univ), ?_, ?_, ?_, ?_⟩
  · intro i
    apply IsOpen.inter
    · split; exact isOpen_interior; exact isOpen_univ
    · split; rename_i hi; exact hi.1
      exact isOpen_univ
  · intro i
    constructor
    · split; exact mem_interior_iff_mem_nhds.mpr (ha i); trivial
    · split; rename_i hi; exact hi.2
      trivial
  · filter_upwards [show Jᶜ ∈ cofinite by simpa, hd] with i hi hi'
    rw [ite_eq_right hi, ite_eq_left hi', Set.univ_inter]
  · intro y hy
    apply hus
    · apply hau
      intro i hi
      exact interior_subset (by simpa only [ite_eq_left hi] using (hy i).1)
    · exact fun i hi => by simpa only [ite_eq_left hi] using (hy i).2


lemma ext [T2Space X] {x y : X} (he : ∀ i, r i x = r i y) : x = y := by
  refine tendsto_nhds_unique (tendsto_id (x:=𝓝 x)) (h.mpr ?_)
  simp only [← he]
  exact h.mp tendsto_id

lemma compact_box [T2Space X]
    (lift : ∀ a : ∀ i, Y i, (∀ᶠ i in cofinite, a i ∈ C i) → ∃ x, ∀ i, r i x = a i)
    (s : ∀ i, Set (Y i)) (hs : ∀ i, IsCompact (s i)) (he : ∀ᶠ i in cofinite, s i ⊆ C i) :
    IsCompact {x | ∀ i, r i x ∈ s i} := by
  have hc (i) : CompactSpace (s i) := isCompact_iff_compactSpace.mp (hs i)
  choose f hf using fun y : ∀ i, s i => lift (fun i => y i) (he.mono fun i hi => hi (y i).property)
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun y => h.mpr (by
    simp only [hf]
    exact ⟨fun i => (continuous_subtype_val.comp (continuous_apply i)).tendsto y,
      (tendsto_snd.eventually he).mono fun yi hi => hi (yi.1 yi.2).property⟩)
  convert! isCompact_range cf
  ext x
  exact ⟨fun hx => ⟨fun i => ⟨_,hx i⟩,h.ext (hf _)⟩, by
    rintro ⟨y,rfl⟩ i; rw [hf]; exact (y i).property⟩

end Rip
end

namespace Ade
variable {K : Type} [Field K] [NumberField K]

lemma rip : Rip (fun r x => get (K:=K) r x) (fun r => B.int K r) :=
  fun {_ _ _ _} => tendsto

lemma rip_place : Rip (fun v : Place K => ⇑v.read) (fun v => v.int) :=
  fun {_ _ _ _} => tendsto_place

lemma ripU : Rip (fun r => ⇑(getU (K:=K) r)) (fun r => B.intU K r) :=
  fun {_ _ _ _} => tendstoU

lemma ripU_place : Rip (fun v : Place K => ⇑v.readU) (fun v => v.intU) :=
  fun {_ _ _ _} => tendstoU_place

lemma compactU_box (s : ∀ r, Set (B K r)ˣ) (hs : ∀ r, IsCompact (s r))
    (he : ∀ᶠ r in cofinite, s r ⊆ B.intU K r) :
    IsCompact {x | ∀ r, getU r x ∈ s r} :=
  ripU.compact_box mkU s hs he

lemma nhdsU {x : (Ade K)ˣ} {s : Set (Ade K)ˣ} :
    s ∈ 𝓝 x ↔ ∃ u : ∀ r, Set (B K r)ˣ,
        (∀ r, IsOpen (u r)) ∧ (∀ r, getU r x ∈ u r) ∧
        (∀ᶠ r in cofinite, u r = B.intU K r) ∧
        {x | ∀ r, getU r x ∈ u r} ⊆ s := by
  refine ⟨ripU.refine_box (Eventually.of_forall fun _ => B.intU_open), ?_⟩
  rintro ⟨u,ho,hx,he,h⟩
  exact mem_of_superset (ripU.box_mem (fun r => (ho r).mem_nhds (hx r))
    (he.mono fun _ e => e.ge)) h
