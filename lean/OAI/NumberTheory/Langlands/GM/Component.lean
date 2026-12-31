module

public import OAI.NumberTheory.Langlands.LAG.Group
public import OAI.NumberTheory.Langlands.LAG.IrredSubgroup

/-!
# The identity component of an algebraic group

Adapted in part from LAG.IrredSubgroup.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


open LAG Set

variable {k : Type} [Field k] {A : Type*}
    [Group A] [Coord k A] [RegularGroup k A]

variable (k) in
/-- The irreducible component of 1. Works even without Zariski closedness. -/
def idComp (G : Subgroup A) : Subgroup A where
  carrier := {x | ∃ s ⊆ (G : Set A), ZIrred k s ∧ 1 ∈ s ∧ x ∈ s}
  one_mem' := ⟨{1}, singleton_subset_iff.mpr G.one_mem, zIrred_singleton, rfl, rfl⟩
  mul_mem' := by
    rintro x y ⟨s,hs,si,s1,hx⟩ ⟨t,ht,ti,t1,hy⟩
    exact ⟨_, image_subset_iff.mpr (fun _ h => G.mul_mem (hs h.1) (ht h.2)),
      (si.prod ti).image RegularMul.mul, ⟨(1,1),⟨s1,t1⟩,one_mul _⟩,
      ⟨(x,y),⟨hx,hy⟩,rfl⟩⟩
  inv_mem' := by
    rintro x ⟨s,hs,si,s1,hx⟩
    exact ⟨_, image_subset_iff.mpr (fun _ h => G.inv_mem (hs h)),
      si.image RegularGroup.inv, ⟨1,s1,inv_one⟩, ⟨x,hx,rfl⟩⟩

variable {G H : Subgroup A}

theorem idComp_le : idComp k G ≤ G := by
  rintro x ⟨_,h,-,-,hx⟩
  exact h hx

theorem subset_idComp {s : Set A} (hs : s ⊆ G) (hi : ZIrred k s) (h1 : 1 ∈ s) :
    s ⊆ idComp k G :=
  fun _ hx => ⟨_,hs,hi,h1,hx⟩

theorem le_idComp (hs : H ≤ G) (hi : ZIrred k (H : Set A)) : H ≤ idComp k G :=
  subset_idComp hs hi H.one_mem

theorem zIrred_idComp : ZIrred k (idComp k G : Set A) where
  nonempty := ⟨1,one_mem _⟩
  subset_or := by
    intro a b ha hb hab
    by_contra! hc
    obtain ⟨x,⟨s,hs,si,s1,hx⟩,hxa⟩ := not_subset.mp hc.1
    obtain ⟨y,⟨t,ht,ti,t1,hy⟩,hyb⟩ := not_subset.mp hc.2
    refine ((si.prod ti).image RegularMul.mul |>.subset_or ha hb ?_).elim
      (fun h => hxa (h ⟨(x,1),⟨hx,t1⟩,mul_one _⟩))
      (fun h => hyb (h ⟨(1,y),⟨s1,hy⟩,one_mul _⟩))
    exact image_subset_iff.mpr fun _ h => hab (mul_mem (subset_idComp hs si s1 h.1)
      (subset_idComp ht ti t1 h.2))

theorem idComp_mono (h : H ≤ G) : idComp k H ≤ idComp k G :=
  le_idComp (idComp_le.trans h) zIrred_idComp

theorem idComp_eq (h : H ≤ G) (h' : idComp k G ≤ H) : idComp k H = idComp k G :=
  le_antisymm (idComp_mono h) (le_idComp h' zIrred_idComp)

@[simp]
theorem idComp_idComp : idComp k (idComp k G) = idComp k G :=
  idComp_eq idComp_le le_rfl

theorem zClosed_idComp (h : ZClosed k (G : Set A)) :
    ZClosed k (idComp k G : Set A) :=
  subset_idComp (zClosure_minimal idComp_le h) zIrred_idComp.zClosure
    (subset_zClosure (one_mem _))

instance idComp_normal : ((idComp k G).subgroupOf G).Normal where
  conj_mem := by
    intro x hx y
    let f (x : A) := y.val * x * y.val⁻¹
    have hf : Regular k f := by unfold f; fun_prop
    have h : f '' (idComp k G) ⊆ G := image_subset_iff.mpr fun _ hu =>
      G.mul_mem (G.mul_mem y.property (idComp_le hu)) (G.inv_mem y.property)
    exact subset_idComp h (zIrred_idComp.image hf) ⟨1,one_mem _,by simp [f]⟩ ⟨x,hx,rfl⟩

theorem div_mem_idComp {s : Set A} (hs : s ⊆ G) (hi : ZIrred k s)
    {x y : A} (hx : x ∈ s) (hy : y ∈ s) : x⁻¹ * y ∈ idComp k G := by
  have h : (fun y => x⁻¹ * y) '' s ⊆ G :=
    image_subset_iff.mpr fun _ hz => G.mul_mem (G.inv_mem (hs hx)) (hs hz)
  exact subset_idComp h (hi.image (by fun_prop)) ⟨_,hx,inv_mul_cancel x⟩ ⟨_,hy,rfl⟩

theorem le_normalizer_idComp : G ≤ Subgroup.normalizer (idComp k G : Set A) :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer idComp_le).mp idComp_normal

instance idComp_finiteIndex [Affine k A] : (idComp k G).IsFiniteRelIndex G := by
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, Subgroup.finiteIndex_iff_finite_quotient,
    ← finite_univ_iff]
  let f : G → A := Subtype.val
  let q : G → G ⧸ (idComp k G).subgroupOf G := QuotientGroup.mk
  have h : ∀ s ⊆ (G : Set A), (q '' (f ⁻¹' s)).Finite := by
    refine irred_induction (k := k) (P := fun s => s ⊆ G → (q '' (f ⁻¹' s)).Finite) ?_ ?_ ?_
    · simp
    · intro a b ha hb hs
      rw [preimage_union,image_union]
      exact (ha (subset_union_left.trans hs)).union (hb (subset_union_right.trans hs))
    · intro a hi ha
      refine Set.Subsingleton.finite ?_
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact QuotientGroup.eq.mpr (div_mem_idComp ha hi hx hy)
  exact (h _ Subset.rfl).subset fun x _ =>
    (QuotientGroup.mk_surjective x).imp fun y hy => ⟨y.property,hy⟩

theorem finite_translates (h : H.IsFiniteRelIndex G) :
    ∃ s ⊆ (G : Set A), s.Finite ∧ ∀ x ∈ G, ∃ y ∈ s, y⁻¹ * x ∈ H := by
  refine ⟨range (fun i : G ⧸ H.subgroupOf G => i.out.val),
    range_subset_iff.mpr (fun i => i.out.property), finite_range _, ?_⟩
  intro x hx
  let i : G ⧸ H.subgroupOf G := (⟨x,hx⟩ : G)
  have h' : i.out⁻¹ * (⟨x,hx⟩ : G) ∈ H.subgroupOf G :=
    QuotientGroup.eq.mp i.out_eq
  exact ⟨_,⟨i,rfl⟩,h'⟩

theorem finite_Icc_of_finiteIndex (h : H.IsFiniteRelIndex G) :
    (Icc H G).Finite := by
  obtain ⟨s,-,hs,cover⟩ := finite_translates h
  let f (J : Subgroup A) := s ∩ (J : Set A)
  have le {J K} (hj : J ∈ Icc H G) (hk : K ∈ Icc H G) (e : f J = f K) :
      J ≤ K := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := cover x (hj.2 hx)
    have hyj : y ∈ J := J.inv_mem_iff.mp ((J.mul_mem_cancel_right hx).mp (hj.1 hxy))
    have hyk : y ∈ f K := e ▸ (show y ∈ f J from ⟨hy,hyj⟩)
    exact (K.mul_mem_cancel_left (K.inv_mem hyk.2)).mp (hk.1 hxy)
  exact (hs.powerset.subset (image_subset_iff.mpr (fun _ _ => inter_subset_left))).of_finite_image
    (fun _ hj _ hk e => le_antisymm (le hj hk e) (le hk hj e.symm))

theorem idComp_zClosure_le_of_finiteIndex (h : H.IsFiniteRelIndex G) :
    idComp k (zClosureGroup k G) ≤ zClosureGroup k H := by
  obtain ⟨s,-,hs,cover⟩ := finite_translates h
  let F (y : A) := (fun x => y⁻¹*x) ⁻¹' zClosure k (H : Set A)
  have hf : ∀ y ∈ s, ZClosed k (F y) :=
    fun _ _ => zClosed_zClosure.preimage (by fun_prop)
  have hsub : zClosure k (G : Set A) ⊆ ⋃ y ∈ s, F y := by
    refine zClosure_minimal ?_ (zClosed_biUnion hs hf)
    intro x hx
    obtain ⟨y,hy,hxy⟩ := cover x hx
    exact mem_biUnion hy (subset_zClosure hxy)
  obtain ⟨y,-,hy⟩ := zIrred_idComp.subset_of_biUnion hs hf
    (show (idComp k (zClosureGroup k G) : Set A) ⊆ _ from
      fun _ hx => hsub (idComp_le hx))
  have hy1 : y⁻¹ * 1 ∈ zClosureGroup k H := hy (one_mem _)
  rw [mul_one] at hy1
  exact fun _ hx => ((zClosureGroup k H).mul_mem_cancel_left hy1).mp (hy hx)

theorem idComp_le_of_finiteIndex (h : H.IsFiniteRelIndex G)
    (hc : ZClosed k (H : Set A)) : idComp k G ≤ H :=
  fun _ hx => hc (idComp_zClosure_le_of_finiteIndex h (idComp_mono le_zClosureGroup hx))

variable [Affine k A]

theorem finite_Icc_idComp : (Icc (idComp k G) G).Finite :=
  finite_Icc_of_finiteIndex idComp_finiteIndex

theorem zClosure_idComp :
    zClosureGroup k (idComp k G) = idComp k (zClosureGroup k G) := by
  refine le_antisymm ?_ (idComp_zClosure_le_of_finiteIndex idComp_finiteIndex)
  exact zClosure_minimal (idComp_mono le_zClosureGroup) (zClosed_idComp zClosed_zClosureGroup)

theorem zClosed_of_sat (hg : ZClosed k (G : Set A))
    {t : Set A} (ht : t ⊆ G)
    (hm : ∀ x ∈ t, ∀ y ∈ idComp k G, x*y ∈ t) : ZClosed k t := by
  obtain ⟨s,-,hs,cover⟩ := finite_translates (H := idComp k G) idComp_finiteIndex
  let F (y : A) := (fun x => y⁻¹*x) ⁻¹' idComp k G
  have e : t = ⋃ y ∈ s ∩ t, F y := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun y hy x hx => ?_)
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := cover x (ht hx)
      have hyt : y ∈ t := by simpa using hm x hx _ (inv_mem hxy)
      exact mem_biUnion ⟨hy,hyt⟩ hxy
    · simpa using hm y hy.2 (y⁻¹*x) hx
  rw [e]
  exact zClosed_biUnion (hs.inter_of_left t) fun _ _ =>
    (zClosed_idComp hg).preimage (by fun_prop)

theorem zClosed_of_between (hg : ZClosed k (G : Set A))
    (h : H ≤ G) (h' : idComp k G ≤ H) : ZClosed k (H : Set A) :=
  zClosed_of_sat hg h fun _ hx _ hy => H.mul_mem hx (h' hy)

theorem zClosed_sdiff (hg : ZClosed k (G : Set A))
    (h' : idComp k G ≤ H) : ZClosed k ((G : Set A) \ H) :=
  zClosed_of_sat hg sdiff_subset fun _ hx _ hy =>
    ⟨G.mul_mem hx.1 (idComp_le hy), fun h => hx.2 ((H.mul_mem_cancel_right (h' hy)).mp h)⟩

theorem dense_between (hg : ZClosed k (G : Set A))
    (h : H ≤ G) (h' : idComp k G ≤ H)
    {s : Set A} (hs : s ⊆ G) (hd : (G : Set A) ⊆ zClosure k s) :
    (H : Set A) ⊆ zClosure k ((H : Set A) ∩ s) := by
  have hsub : zClosure k s ⊆ zClosure k ((H : Set A) ∩ s) ∪ ((G : Set A) \ H) :=
    zClosure_minimal (fun x hx => by
      by_cases h : x ∈ H
      · exact Or.inl (subset_zClosure ⟨h,hx⟩)
      · exact Or.inr ⟨hs hx,h⟩) (zClosed_zClosure.union (zClosed_sdiff hg h'))
  exact fun _ hx => (hsub (hd (h hx))).resolve_right fun hx' => hx'.2 hx

theorem component_rep (hg : ZClosed k (G : Set A))
    {s : Set A} (hs : s ⊆ G) (hd : (G : Set A) ⊆ zClosure k s)
    {x : A} (hx : x ∈ G) :
    ∃ y ∈ s, x⁻¹ * y ∈ idComp k G := by
  by_contra! hn
  have hsub : zClosure k s ⊆ (fun y => x⁻¹*y) ⁻¹' ((G : Set A) \ idComp k G) :=
    zClosure_minimal (fun y hy => ⟨G.mul_mem (G.inv_mem hx) (hs hy),hn y hy⟩)
      ((zClosed_sdiff hg le_rfl).preimage (by fun_prop))
  exact (hsub (hd hx)).2 (by change x⁻¹*x ∈ idComp k G; simp)

end OAI.NumberTheory.Langlands.GM
