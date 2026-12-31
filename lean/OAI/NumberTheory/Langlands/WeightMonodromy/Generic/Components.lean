module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Monodromy

/-!
# Components in algebraic groups
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open Set LAG

variable {k G : Type} [Field k] [Group G] [Coord k G] [RegularGroup k G]

variable (k) in
abbrev chain (x : G) := {s : Set G // ZIrred k s ∧ x ∈ s}

variable (k) in
/-- Component through x. -/
def part (x : G) : Set G := ⋃ s : chain k x, s.val

omit [Group G] [RegularGroup k G] in
theorem subset_part {x : G} {s : Set G} (hs : ZIrred k s) (hx : x ∈ s) :
    s ⊆ part k x :=
  subset_iUnion (fun i : chain k x => i.val) ⟨s,hs,hx⟩

omit [Group G] [RegularGroup k G] in
theorem mem_part {x : G} : x ∈ part k x :=
  subset_part zIrred_singleton rfl rfl

theorem part_irred (x : G) : ZIrred k (part k x) := by
  have : Nonempty (chain k x) := ⟨{x},zIrred_singleton,rfl⟩
  refine zIrred_iUnion ?_ (fun s => s.property.1)
  rintro ⟨s,hs,hx⟩ ⟨t,ht,hy⟩
  let f : G × G → G := fun p => p.1 * x⁻¹ * p.2
  have hf : Regular k f := (regular_fst.mul regular_const).mul regular_snd
  have le : s ⊆ f '' (s ×ˢ t) := fun y h => ⟨(y,x),⟨h,hy⟩,by simp [f]⟩
  exact ⟨⟨_,(hs.prod ht).image hf,le hx⟩,le,fun y h =>
    ⟨(x,y),⟨hx,h⟩,by simp [f]⟩⟩

theorem part_component (x : G) : Component k (part k x) :=
  ⟨part_irred _,fun _ ht le => subset_part ht (le mem_part)⟩

variable {x y : G} {S : Set G}

theorem Component.eq_part (h : Component k S) (hx : x ∈ S) : S = part k x :=
  le_antisymm (subset_part h.1 hx) (h.2 (part_irred x) (subset_part h.1 hx))

theorem part_closed : ZClosed k (part k x) :=
  subset_part (part_irred x).zClosure (subset_zClosure mem_part)

theorem part_regular {f : G → G} (hf : Regular k f) (h : y ∈ part k x) :
    f y ∈ part k (f x) :=
  subset_part ((part_irred _).image hf) ⟨x,mem_part,rfl⟩ ⟨y,h,rfl⟩

theorem mem_part_iff : y ∈ part k x ↔ y*x⁻¹ ∈ part k (1 : G) := by
  constructor
  · intro h
    simpa using part_regular (regular_id.mul (regular_const (y:=x⁻¹))) h
  · intro h
    simpa using part_regular (regular_id.mul (regular_const (y:=x))) h

variable (k G) in
/-- Identity component. -/
def body : Subgroup G where
  carrier := part k 1
  one_mem' := mem_part
  inv_mem' hx := by simpa using part_regular regular_id.inv hx
  mul_mem' {x y} hx hy := by
    rw [(part_component (k:=k) _).eq_part hy,mem_part_iff]
    simpa

instance : (body k G).Normal where
  conj_mem x hx a := by
    change _ ∈ part k (1 : G)
    simpa using part_regular (((regular_const (y:=a)).mul regular_id).mul
      (regular_const (y:=a⁻¹))) (show x ∈ part k 1 from hx)

variable [Affine k G]

private theorem part_finite : (range (part k : G → Set G)).Finite := by
  rw [← image_univ]
  refine zClosed_induction k (P:=fun s => (part k '' s).Finite) ?_ zClosed_univ
  intro s hs ih
  by_cases h : (part k '' s).Finite
  · exact h
  obtain ⟨x,hx⟩ : s.Nonempty := by
    by_contra! e
    simp [e] at h
  have irr : ZIrred k s := by
    refine ⟨⟨x,hx⟩,?_⟩
    intro a b ha hb le
    by_contra! e
    apply h
    have eq : s = s ∩ a ∪ s ∩ b := by rw [←inter_union_distrib_left,inter_eq_self_of_subset_left le]
    rw [eq,image_union]
    exact (ih _ (hs.inter ha)
      ⟨inter_subset_left,fun w => e.1 (w.trans inter_subset_right)⟩).union
      (ih _ (hs.inter hb) ⟨inter_subset_left,fun w => e.2 (w.trans inter_subset_right)⟩)
  exact (finite_singleton (part k x)).subset (image_subset_iff.mpr fun y hy =>
    ((part_component x).eq_part (subset_part irr hx hy)).symm)

theorem Component.finite : {S : Set G | Component k S}.Finite :=
  part_finite.subset fun S h => by
    change Component k S at h
    obtain ⟨x,hx⟩ := h.1.nonempty
    exact ⟨x,(h.eq_part hx).symm⟩

theorem part_compl_closed : ZClosed k (part k x)ᶜ := by
  let T := (range (part k : G → Set G)) \ {part k x}
  have eq : (part k x)ᶜ = ⋃ t ∈ T, t := by
    refine Subset.antisymm (fun y hy => mem_biUnion
      (show part k y ∈ T from ⟨⟨_,rfl⟩,fun (e : part k y = _) => hy (e ▸ mem_part)⟩)
      mem_part) (iUnion₂_subset ?_)
    rintro _ ⟨⟨y,rfl⟩,ne⟩ z hz w
    exact ne (((part_component y).eq_part hz).trans ((part_component x).eq_part w).symm)
  rw [eq]
  refine zClosed_biUnion (part_finite.sdiff) ?_
  rintro _ ⟨⟨y,rfl⟩,-⟩
  exact part_closed

theorem Component.dense (comp : Component k S) {s : Set G} (d : ZDense k s) :
    S ⊆ zClosure k (s ∩ S) := by
  intro x hx
  have closed : ZClosed k Sᶜ := by rw [comp.eq_part hx]; exact part_compl_closed
  have le : s ⊆ (s ∩ S) ∪ Sᶜ := by grind
  have h := zClosure_mono le (d.mem_zClosure x)
  rw [zClosure_union,closed.zClosure_eq] at h
  exact h.resolve_right (fun w => w hx)

theorem Component.hit (comp : Component k S) {s : Set G} (d : ZDense k s) :
    (s ∩ S).Nonempty := by
  by_contra! e
  obtain ⟨x,hx⟩ := comp.1.nonempty
  simpa [e] using comp.dense d hx

omit [Affine k G] in
theorem body_dense {A : Type} [Group A] (J : Subgroup A) [Finite (A ⧸ J)]
    {f : A →* G} (d : ZDense k (range f)) :
    part k (1 : G) ⊆ zClosure k (f '' J) := by
  let B := zClosureGroup k (J.map f)
  let T (i : A ⧸ J) : Set G := {g | (f i.out)⁻¹ * g ∈ B}
  have closed (i) : ZClosed k (T i) :=
    zClosed_zClosureGroup.preimage (regular_const.mul regular_id)
  have cover : range f ⊆ ⋃ i, T i := by
    rintro _ ⟨a,rfl⟩
    let i : A ⧸ J := a
    refine mem_iUnion.mpr ⟨i,le_zClosureGroup ?_⟩
    rw [← map_inv,← map_mul]
    exact Subgroup.mem_map_of_mem f (QuotientGroup.eq.mp (Quotient.out_eq i))
  have all (x) := zClosure_minimal cover (zClosed_iUnion closed) (d.mem_zClosure x)
  obtain ⟨i,hi⟩ := (part_irred (1 : G)).subset_of_iUnion closed (fun x _ => all x)
  intro x hx
  have h := B.mul_mem (B.inv_mem (hi mem_part)) (hi hx)
  change x ∈ B
  simpa using h

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
