module

public import OAI.NumberTheory.Langlands.LAG.Regular

/-!
# Zariski closure and irreducibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG

open Function Set

variable {k : Type} [Field k] {X Y : Type*} [Coord k X] [Coord k Y]
  {s t : Set X} {u : Set Y} {x : X} {f : X → Y}

section Closure

lemma mem_zClosure_iff :
    x ∈ zClosure k s ↔
      ∀ p : X → k, Regular k p → (∀ y ∈ s, p y = 0) → p x = 0 :=
  ⟨fun h _ hp => h hp.mem, fun h _ hp => h _ (regular_iff_mem.mpr hp)⟩

lemma exists_regular_of_notMem_zClosure (h : x ∉ zClosure k s) :
    ∃ p : X → k, Regular k p ∧ (∀ y ∈ s, p y = 0) ∧ p x ≠ 0 := by
  rw [mem_zClosure_iff] at h
  push Not at h
  exact h

lemma subset_zClosure : s ⊆ zClosure k s :=
  fun _ hx _ _ hp => hp _ hx

lemma zClosure_mono (h : s ⊆ t) : zClosure k s ⊆ zClosure k t :=
  fun _ hx _ hp hpt => hx hp (fun _ hy => hpt _ (h hy))

lemma zClosed_zClosure : ZClosed k (zClosure k s) :=
  fun _ hx _ hp hs => hx hp (fun _ hy => hy hp hs)

lemma zClosure_minimal (h : s ⊆ t) (ht : ZClosed k t) : zClosure k s ⊆ t :=
  (zClosure_mono h).trans ht

lemma ZClosed.zClosure_eq (h : ZClosed k s) : zClosure k s = s :=
  subset_antisymm h subset_zClosure

@[simp]
lemma zClosure_zClosure : zClosure k (zClosure k s) = zClosure k s :=
  zClosed_zClosure.zClosure_eq

lemma ZClosed.exists_regular (hs : ZClosed k s) (hx : x ∉ s) :
    ∃ p : X → k, Regular k p ∧ (∀ y ∈ s, p y = 0) ∧ p x ≠ 0 :=
  exists_regular_of_notMem_zClosure fun h => hx (hs h)

lemma zClosed_empty : ZClosed k (∅ : Set X) :=
  fun _ hx => one_ne_zero (hx (const_mem_coord 1) (by simp))

lemma zClosed_univ : ZClosed k (univ : Set X) := subset_univ _

@[simp] lemma zClosure_empty : zClosure k (∅ : Set X) = ∅ := zClosed_empty.zClosure_eq
@[simp] lemma zClosure_univ : zClosure k (univ : Set X) = univ := zClosed_univ.zClosure_eq

lemma zClosed_iInter {ι : Sort*} {a : ι → Set X} (h : ∀ i, ZClosed k (a i)) :
    ZClosed k (⋂ i, a i) :=
  subset_iInter fun i => zClosure_minimal (iInter_subset _ _) (h i)

lemma ZClosed.inter (hs : ZClosed k s) (ht : ZClosed k t) : ZClosed k (s ∩ t) :=
  subset_inter (zClosure_minimal inter_subset_left hs) (zClosure_minimal inter_subset_right ht)

lemma ZClosed.union (hs : ZClosed k s) (ht : ZClosed k t) : ZClosed k (s ∪ t) := by
  intro x hx
  by_contra! h
  rw [mem_union, not_or] at h
  obtain ⟨p, hp, hps, hpx⟩ := hs.exists_regular h.1
  obtain ⟨q, hq, hqt, hqx⟩ := ht.exists_regular h.2
  refine mul_ne_zero hpx hqx (hx (hp.mul hq).mem ?_)
  rintro y (hy | hy)
  · rw [hps y hy, zero_mul]
  · rw [hqt y hy, mul_zero]

lemma zClosed_biUnion {ι : Type*} {I : Set ι} (hI : I.Finite) {a : ι → Set X}
    (h : ∀ i ∈ I, ZClosed k (a i)) : ZClosed k (⋃ i ∈ I, a i) := by
  induction I, hI using Set.Finite.induction_on with
  | empty => simpa using zClosed_empty (k := k) (X := X)
  | @insert i I _ _ ih =>
    rw [biUnion_insert]
    exact (h i (mem_insert ..)).union (ih fun j hj => h j (mem_insert_of_mem _ hj))

lemma zClosed_iUnion {ι : Type*} [Finite ι] {a : ι → Set X}
    (h : ∀ i, ZClosed k (a i)) : ZClosed k (⋃ i, a i) := by
  simpa using zClosed_biUnion (finite_univ (α := ι)) (fun i _ => h i)

lemma zClosure_union : zClosure k (s ∪ t) = zClosure k s ∪ zClosure k t :=
  subset_antisymm
    (zClosure_minimal (union_subset_union subset_zClosure subset_zClosure)
      (zClosed_zClosure.union zClosed_zClosure))
    (union_subset (zClosure_mono subset_union_left) (zClosure_mono subset_union_right))

end Closure

lemma Regular.mapsTo_zClosure (hf : Regular k f) (h : MapsTo f s u) :
    MapsTo f (zClosure k s) (zClosure k u) :=
  fun _ hx _ hp hu => hx (hf hp) (fun _ hy => hu _ (h hy))

lemma ZClosed.preimage (hu : ZClosed k u) (hf : Regular k f) : ZClosed k (f ⁻¹' u) :=
  fun _ hx => hu (hf.mapsTo_zClosure (fun _ => id) hx)

lemma Regular.zClosure_image (hf : Regular k f) :
    zClosure k (f '' zClosure k s) = zClosure k (f '' s) := by
  exact subset_antisymm
    (zClosure_minimal (hf.mapsTo_zClosure (mapsTo_image f s)).image_subset zClosed_zClosure)
    (zClosure_mono (image_mono subset_zClosure))

lemma zClosed_eq {g : X → Y} (hf : Regular k f) (hg : Regular k g) :
    ZClosed k {x | f x = g x} := by
  intro x hx
  refine eq_of_forall_regular k fun p hp => sub_eq_zero.mp ?_
  exact hx ((hp.comp hf).sub (hp.comp hg)).mem fun _ hy => sub_eq_zero.mpr (congrArg p hy)

lemma zClosed_singleton : ZClosed k ({x} : Set X) :=
  zClosed_eq regular_id regular_const

lemma zClosed_finite (h : s.Finite) : ZClosed k s := by
  rw [← biUnion_of_singleton s]
  exact zClosed_biUnion h (fun _ _ => zClosed_singleton)

lemma Regular.eqOn_zClosure {g : X → Y} (hf : Regular k f) (hg : Regular k g)
    (h : EqOn f g s) : EqOn f g (zClosure k s) :=
  zClosure_minimal h (zClosed_eq hf hg)

lemma ZClosed.prod (hs : ZClosed k s) (hu : ZClosed k u) : ZClosed k (s ×ˢ u) :=
  (hs.preimage regular_fst).inter (hu.preimage regular_snd)

lemma zClosure_prod : zClosure k (s ×ˢ u) = zClosure k s ×ˢ zClosure k u := by
  apply subset_antisymm
  · exact zClosure_minimal (prod_mono subset_zClosure subset_zClosure)
      (zClosed_zClosure.prod zClosed_zClosure)
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_zClosure_iff] at *
    intro p hp h
    apply hx _ (hp.comp (regular_id.prodMk (regular_const (y := y))))
    exact fun x hx => hy _ (hp.comp ((regular_const (y := x)).prodMk regular_id))
      (fun y hy => h _ ⟨hx, hy⟩)


section Dense

lemma zDense_univ : ZDense k (univ : Set X) := zClosure_univ

lemma zDense_iff_forall_mem : ZDense k s ↔ ∀ x, x ∈ zClosure k s :=
  eq_univ_iff_forall

lemma ZDense.mem_zClosure (h : ZDense k s) (x : X) : x ∈ zClosure k s :=
  zDense_iff_forall_mem.mp h x

lemma zDense_iff_regular : ZDense k s ↔
    ∀ p : X → k, Regular k p → (∀ x ∈ s, p x = 0) → ∀ x, p x = 0 :=
  zDense_iff_forall_mem.trans
    ⟨fun h _ hp hs x => h x hp.mem hs,
     fun h x => mem_zClosure_iff.mpr (fun p hp hs => h p hp hs x)⟩

lemma ZDense.mono (hs : ZDense k s) (h : s ⊆ t) : ZDense k t :=
  zDense_iff_forall_mem.mpr fun x => zClosure_mono h (hs.mem_zClosure x)

lemma ZDense.ext (hs : ZDense k s) {g : X → Y} (hf : Regular k f) (hg : Regular k g)
    (h : EqOn f g s) : f = g :=
  funext fun x => hf.eqOn_zClosure hg h (hs.mem_zClosure x)

lemma ZDense.prod (hs : ZDense k s) (hu : ZDense k u) : ZDense k (s ×ˢ u) := by
  rw [ZDense, zClosure_prod, hs, hu, univ_prod_univ]

lemma ZDense.image (hs : ZDense k s) (hf : Regular k f) (hd : ZDense k (range f)) :
    ZDense k (f '' s) := by
  rw [ZDense, ← hf.zClosure_image, hs, image_univ, hd]

omit [Coord k X] in
lemma zDense_range_of_surjective (h : Surjective f) : ZDense k (range f) := by
  rw [h.range_eq]
  exact zDense_univ

lemma Regular.pull_injective_iff (hf : Regular k f) :
    Injective hf.pull ↔ ZDense k (range f) := by
  constructor
  · intro hinj
    rw [zDense_iff_regular]
    intro p hp h x
    let q : coord k Y := ⟨p, hp.mem⟩
    have : q = 0 := hinj (Subtype.ext (funext fun y => h _ (mem_range_self y)))
    exact congrArg (point k x) this
  · intro hd p q heq
    refine Subtype.ext (hd.ext (regular_iff_mem.mpr p.property)
      (regular_iff_mem.mpr q.property) ?_)
    rintro _ ⟨x, rfl⟩
    exact congrArg (point k x) heq

end Dense

section Induced

lemma Regular.zClosure_eq_preimage (hf : Regular k f) (hsurj : Surjective hf.pull) :
    zClosure k s = f ⁻¹' zClosure k (f '' s) := by
  apply subset_antisymm (hf.mapsTo_zClosure (mapsTo_image f s))
  intro x hx p hp h
  obtain ⟨q, hq⟩ := hsurj ⟨p, hp⟩
  have eq : p = q.val ∘ f := congrArg Subtype.val hq.symm
  subst p
  change f x ∈ zClosure k (f '' s) at hx
  exact hx q.property (forall_mem_image.mpr h)

lemma ZClosed.image (hs : ZClosed k s) (hf : Regular k f) (hsurj : Surjective hf.pull)
    (hr : ZClosed k (range f)) : ZClosed k (f '' s) := by
  intro y hy
  obtain ⟨x, rfl⟩ := zClosure_minimal (image_subset_range f s) hr hy
  refine ⟨x, hs ?_, rfl⟩
  rw [hf.zClosure_eq_preimage hsurj]
  exact hy

lemma zClosure_subtype {p : X → Prop} {v : Set (Subtype p)} :
    zClosure k v = Subtype.val ⁻¹' zClosure k (Subtype.val '' v) :=
  regular_subtype_val.zClosure_eq_preimage subtype_val_pull_surjective

lemma zClosed_subtype_iff (hs : ZClosed k s) {v : Set s} :
    ZClosed k v ↔ ZClosed k (Subtype.val '' v) := by
  refine ⟨fun h => h.image regular_subtype_val subtype_val_pull_surjective
    (by rwa [Subtype.range_val]), fun h => ?_⟩
  rw [← preimage_image_eq v Subtype.val_injective]
  exact h.preimage regular_subtype_val

lemma zDense_subtype_iff {v : Set s} :
    ZDense k v ↔ s ⊆ zClosure k (Subtype.val '' v) := by
  rw [ZDense, zClosure_subtype, preimage_eq_univ_iff, Subtype.range_val]

lemma zDense_subtype_of_subset (hst : s ⊆ t) (ht : t ⊆ zClosure k s) :
    ZDense k ((Subtype.val : t → X) ⁻¹' s) := by
  rwa [zDense_subtype_iff, image_preimage_eq_of_subset (by rwa [Subtype.range_val])]

end Induced

section Irreducible

lemma zIrred_singleton : ZIrred k ({x} : Set X) where
  nonempty := singleton_nonempty x
  subset_or _ _ := by simp

lemma ZIrred.of_subset_zClosure (hs : ZIrred k s) (h : s ⊆ t) (h' : t ⊆ zClosure k s) :
    ZIrred k t where
  nonempty := hs.nonempty.mono h
  subset_or ha hb ht := (hs.subset_or ha hb (h.trans ht)).imp
    (fun h => h'.trans (zClosure_minimal h ha))
    (fun h => h'.trans (zClosure_minimal h hb))

lemma ZIrred.zClosure (hs : ZIrred k s) : ZIrred k (zClosure k s) :=
  hs.of_subset_zClosure subset_zClosure Subset.rfl

lemma zIrred_zClosure_iff : ZIrred k (zClosure k s) ↔ ZIrred k s := by
  refine ⟨fun h => ⟨?_, ?_⟩, ZIrred.zClosure⟩
  · by_contra! he
    exact h.nonempty.ne_empty (by rw [he, zClosure_empty])
  · exact fun ha hb hs =>
      (h.subset_or ha hb (zClosure_minimal hs (ha.union hb))).imp
        (subset_zClosure.trans) (subset_zClosure.trans)

lemma ZIrred.image (hs : ZIrred k s) (hf : Regular k f) : ZIrred k (f '' s) where
  nonempty := hs.nonempty.image f
  subset_or ha hb := by
    simp only [image_subset_iff]
    exact hs.subset_or (ha.preimage hf) (hb.preimage hf)

lemma ZIrred.range (h : ZIrred k (univ : Set X)) (hf : Regular k f) :
    ZIrred k (range f) := by
  rw [← image_univ]
  exact h.image hf

lemma Regular.zIrred_image_iff (hf : Regular k f) (hsurj : Surjective hf.pull) :
    ZIrred k (f '' s) ↔ ZIrred k s := by
  refine ⟨fun h => ⟨h.nonempty.of_image, ?_⟩, fun h => h.image hf⟩
  intro a b ha hb hs
  rw [← ha.zClosure_eq, ← hb.zClosure_eq, hf.zClosure_eq_preimage hsurj,
    hf.zClosure_eq_preimage hsurj, ← image_subset_iff, ← image_subset_iff]
  apply h.subset_or zClosed_zClosure zClosed_zClosure
  refine (image_mono hs).trans ?_
  rw [image_union]
  exact union_subset_union subset_zClosure subset_zClosure

lemma zIrred_subtype_iff {v : Set s} :
    ZIrred k v ↔ ZIrred k (Subtype.val '' v) :=
  (regular_subtype_val.zIrred_image_iff subtype_val_pull_surjective).symm

lemma zIrred_univ_subtype_iff :
    ZIrred k (univ : Set s) ↔ ZIrred k s := by
  rw [zIrred_subtype_iff, image_univ, Subtype.range_val]

lemma ZIrred.subset_zClosure_sdiff (hs : ZIrred k s) (ht : ZClosed k t) (h : ¬ s ⊆ t) :
    s ⊆ LAG.zClosure k (s \ t) :=
  (hs.subset_or ht zClosed_zClosure (by
    intro x hx
    by_cases h : x ∈ t
    · exact Or.inl h
    · exact Or.inr (subset_zClosure ⟨hx, h⟩))).resolve_left h

lemma ZIrred.subset_of_biUnion {ι : Type*} {I : Set ι} (hs : ZIrred k s) (hI : I.Finite)
    {a : ι → Set X} (ha : ∀ i ∈ I, ZClosed k (a i)) (h : s ⊆ ⋃ i ∈ I, a i) :
    ∃ i ∈ I, s ⊆ a i := by
  induction I, hI using Set.Finite.induction_on with
  | empty =>
    exfalso
    exact hs.nonempty.ne_empty (by simpa using h)
  | @insert i I _ hI ih =>
    rw [biUnion_insert] at h
    have h' : ∀ j ∈ I, ZClosed k (a j) := fun j hj => ha j (mem_insert_of_mem _ hj)
    rcases hs.subset_or (ha i (mem_insert ..)) (zClosed_biUnion hI h') h with hi | h
    · exact ⟨i, mem_insert .., hi⟩
    · obtain ⟨j, hj, h⟩ := ih h' h
      exact ⟨j, mem_insert_of_mem _ hj, h⟩

lemma ZIrred.subset_of_iUnion {ι : Type*} [Finite ι] (hs : ZIrred k s)
    {a : ι → Set X} (ha : ∀ i, ZClosed k (a i)) (h : s ⊆ ⋃ i, a i) :
    ∃ i, s ⊆ a i := by
  simpa using hs.subset_of_biUnion finite_univ (fun i _ => ha i) (by simpa using h)

lemma ZIrred.prod (hs : ZIrred k s) (hu : ZIrred k u) : ZIrred k (s ×ˢ u) where
  nonempty := hs.nonempty.prod hu.nonempty
  subset_or {a b} ha hb h := by
    let fiber (a : Set (X × Y)) : Set X := {x | u ⊆ Prod.mk x ⁻¹' a}
    have closed {a} (ha : ZClosed k a) : ZClosed k (fiber a) := by
      have eq : fiber a = ⋂ y ∈ u, (fun x => (x, y)) ⁻¹' a := by
        ext x; simp only [mem_iInter]; exact Iff.rfl
      rw [eq]
      exact zClosed_iInter fun y => zClosed_iInter fun _ =>
        ha.preimage (regular_id.prodMk regular_const)
    have sub : s ⊆ fiber a ∪ fiber b := by
      intro x hx
      have hr : Regular k (Prod.mk x : Y → X × Y) := regular_const.prodMk regular_id
      exact hu.subset_or (ha.preimage hr) (hb.preimage hr)
        (fun _ hy => h ⟨hx, hy⟩)
    exact (hs.subset_or (closed ha) (closed hb) sub).imp
      (fun h _ hx => h hx.1 hx.2) (fun h _ hx => h hx.1 hx.2)

/-- Directed union of irreducible sets. -/
lemma zIrred_iUnion {ι : Type*} [Nonempty ι] {a : ι → Set X} (hd : Directed (· ⊆ ·) a)
    (h : ∀ i, ZIrred k (a i)) : ZIrred k (⋃ i, a i) where
  nonempty := by
    inhabit ι
    exact (h default).nonempty.mono (subset_iUnion _ _)
  subset_or hb hc hs := by
    simp only [iUnion_subset_iff] at *
    by_contra hor
    rw [not_or, not_forall, not_forall] at hor
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hor
    obtain ⟨l, hil, hjl⟩ := hd i j
    exact ((h l).subset_or hb hc (hs l)).elim (fun h => hi (hil.trans h))
      (fun h => hj (hjl.trans h))

end Irreducible

end OAI.NumberTheory.Langlands.LAG
