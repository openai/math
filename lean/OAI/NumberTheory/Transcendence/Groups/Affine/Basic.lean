module
public import OAI.NumberTheory.Transcendence.Groups.Affine.Coordinates

/-!
# Zariski topology and affine spaces

Basic results:
* The closed sets are given by equations.
* Regular maps are continuous, inducing maps are topologically inducing.
* A subspace of an affine variety is affine (with the induced coordinates)
  iff it is closed. Units of affine monoids, in particular GL, are affine.
* Closures including conjugates, `zClosureOver`.

One can temporarily work with the Zariski topology via
`attribute [local instance high] zariski` or `letI := zariski X`.
This intentionally overrides the usual topology for complex numbers,
products, subtypes etc. For the public API we generally prefer the
names `ZClosed`, `zClosure` etc. to reduce the risk of ambiguity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set Topology TopologicalSpace

attribute [local instance high] zariski

variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {s t : Set X} {x : X}

/-! ## Basic sets -/

theorem ZOpen.isOpen (h : ZOpen s) : IsOpen s := h

theorem ZClosed.isClosed (h : ZClosed s) : IsClosed s := h

@[simp] theorem zClosed_univ : ZClosed (univ : Set X) := isClosed_univ

@[simp] theorem zClosed_empty : ZClosed (∅ : Set X) := isClosed_empty

@[simp] theorem zOpen_univ : ZOpen (univ : Set X) := isOpen_univ

@[simp] theorem zOpen_empty : ZOpen (∅ : Set X) := isOpen_empty

theorem ZClosed.compl (h : ZClosed s) : ZOpen sᶜ := h.isClosed.isOpen_compl

theorem ZOpen.compl (h : ZOpen s) : ZClosed sᶜ := h.isOpen.isClosed_compl

@[simp] theorem zClosed_compl_iff : ZClosed sᶜ ↔ ZOpen s := isClosed_compl_iff

@[simp] theorem zOpen_compl_iff : ZOpen sᶜ ↔ ZClosed s := isOpen_compl_iff

theorem ZClosed.union (hs : ZClosed s) (ht : ZClosed t) : ZClosed (s ∪ t) :=
  hs.isClosed.union ht

theorem ZClosed.inter (hs : ZClosed s) (ht : ZClosed t) : ZClosed (s ∩ t) :=
  hs.isClosed.inter ht

theorem ZOpen.union (hs : ZOpen s) (ht : ZOpen t) : ZOpen (s ∪ t) :=
  hs.isOpen.union ht

theorem ZOpen.inter (hs : ZOpen s) (ht : ZOpen t) : ZOpen (s ∩ t) :=
  hs.isOpen.inter ht

theorem ZClosed.sdiff (hs : ZClosed s) (ht : ZOpen t) : ZClosed (s \ t) :=
  hs.isClosed.sdiff ht

theorem ZOpen.sdiff (hs : ZOpen s) (ht : ZClosed t) : ZOpen (s \ t) :=
  hs.isOpen.sdiff ht

section

variable {ι : Sort*} {u : ι → Set X}

theorem zClosed_iInter (hu : ∀ i, ZClosed (u i)) : ZClosed (⋂ i, u i) :=
  isClosed_iInter hu

theorem zClosed_sInter {U : Set (Set X)} (h : ∀ t ∈ U, ZClosed t) : ZClosed (⋂₀ U) :=
  isClosed_sInter h

theorem zOpen_iUnion (hu : ∀ i, ZOpen (u i)) : ZOpen (⋃ i, u i) :=
  isOpen_iUnion hu

theorem zClosed_iUnion [Finite ι] (hu : ∀ i, ZClosed (u i)) : ZClosed (⋃ i, u i) :=
  isClosed_iUnion_of_finite hu

theorem zOpen_iInter [Finite ι] (hu : ∀ i, ZOpen (u i)) : ZOpen (⋂ i, u i) :=
  isOpen_iInter_of_finite hu

theorem zClosed_setOf_forall {p : X → ι → Prop} (hp : ∀ i, ZClosed {x | p x i}) :
    ZClosed {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact zClosed_iInter hp

end

theorem subset_zClosure : s ⊆ zClosure s := subset_closure

theorem zClosed_zClosure : ZClosed (zClosure s) := isClosed_closure

theorem ZClosed.zClosure_eq (h : ZClosed s) : zClosure s = s := h.isClosed.closure_eq

theorem zClosure_minimal (h : s ⊆ t) (ht : ZClosed t) : zClosure s ⊆ t := closure_minimal h ht

theorem zClosure_mono (h : s ⊆ t) : zClosure s ⊆ zClosure t := closure_mono h

@[simp] theorem zClosure_zClosure : zClosure (zClosure s) = zClosure s :=
  zClosed_zClosure.zClosure_eq

@[simp] theorem zClosure_empty : zClosure (∅ : Set X) = ∅ := zClosed_empty.zClosure_eq

@[simp] theorem zClosure_univ : zClosure (univ : Set X) = univ := zClosed_univ.zClosure_eq

theorem zClosure_union : zClosure (s ∪ t) = zClosure s ∪ zClosure t := closure_union

@[simp] theorem zClosure_nonempty : (zClosure s).Nonempty ↔ s.Nonempty := closure_nonempty_iff

theorem ZOpen.inter_zClosure (hs : ZOpen s) :
    s ∩ zClosure t ⊆ zClosure (s ∩ t) :=
  hs.isOpen.inter_closure

/-! ## Closed sets and equations -/

/-- The principal opens are a basis. -/
theorem isTopologicalBasis_zariski :
    IsTopologicalBasis (range fun f : coords X => {x | f.val x ≠ 0}) := by
  have h : univ ∈ range fun f : coords X => {x | f.val x ≠ 0} := by
    refine ⟨1, ?_⟩
    exact eq_univ_of_forall fun _ => (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [← insert_eq_of_mem h]
  apply isTopologicalBasis_of_subbasis_of_inter rfl
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  exact ⟨f * g, Set.ext fun _ => mul_ne_zero_iff⟩

theorem zOpen_coord_ne_zero (f : coords X) : ZOpen {x | f.val x ≠ 0} :=
  isTopologicalBasis_zariski.isOpen (mem_range_self f)

theorem zClosed_coord_eq_zero (f : coords X) : ZClosed {x | f.val x = 0} :=
  zOpen_compl_iff.mp (zOpen_coord_ne_zero f)

theorem Regular.zClosed_eq_zero {f : X → ℂ} (hf : Regular f) : ZClosed {x | f x = 0} :=
  zClosed_coord_eq_zero hf.coord

theorem Regular.zOpen_ne_zero {f : X → ℂ} (hf : Regular f) : ZOpen {x | f x ≠ 0} :=
  zOpen_coord_ne_zero hf.coord

theorem ZOpen.exists_coord (hs : ZOpen s) (hx : x ∈ s) :
    ∃ f : coords X, f.val x ≠ 0 ∧ {x | f.val x ≠ 0} ⊆ s := by
  obtain ⟨_, ⟨f, rfl⟩, h⟩ := isTopologicalBasis_zariski.exists_subset_of_mem_open hx hs
  exact ⟨f, h⟩

theorem ZClosed.exists_coord (hs : ZClosed s) (hx : x ∉ s) :
    ∃ f : coords X, (∀ y ∈ s, f.val y = 0) ∧ f.val x ≠ 0 := by
  obtain ⟨f, hx', h⟩ := hs.compl.exists_coord hx
  exact ⟨f, fun _ hy => of_not_not fun hy' => h hy' hy, hx'⟩

theorem mem_zClosure_iff :
    x ∈ zClosure s ↔ ∀ f : coords X, (∀ y ∈ s, f.val y = 0) → f.val x = 0 := by
  constructor
  · intro hx f hf
    exact zClosure_minimal (fun y hy => hf y hy) (zClosed_coord_eq_zero f) hx
  · intro h
    by_contra hx
    obtain ⟨f, hf, hf'⟩ := zClosed_zClosure.exists_coord hx
    exact hf' (h f fun y hy => hf y (subset_zClosure hy))

theorem ZClosed.mem_iff (hs : ZClosed s) :
    x ∈ s ↔ ∀ f : coords X, (∀ y ∈ s, f.val y = 0) → f.val x = 0 := by
  rw [← mem_zClosure_iff, hs.zClosure_eq]

theorem mem_zClosure_iff_regular :
    x ∈ zClosure s ↔
      ∀ f : X → ℂ, Regular f → (∀ y ∈ s, f y = 0) → f x = 0 :=
  mem_zClosure_iff.trans
    ⟨fun h _ hf => h hf.coord, fun h f => h f.val (regular_coord f)⟩

theorem ZInducing.mem_zClosure_iff_polynomial {ι : Type} {g : X → ι → ℂ}
    (hg : ZInducing g) :
    x ∈ zClosure s ↔ ∀ p : MvPolynomial ι ℂ,
      (∀ y ∈ s, MvPolynomial.eval (g y) p = 0) → MvPolynomial.eval (g x) p = 0 := by
  rw [mem_zClosure_iff_regular]
  refine ⟨fun h p => h _ (hg.regular.mv_eval p), fun h f hf hz => ?_⟩
  obtain ⟨p, hp⟩ := hg.regular_iff_polynomial.mp hf
  exact (hp x).symm.trans (h p fun y hy => (hp y).trans (hz y hy))

/-! ## Continuity and inducing -/

theorem Regular.continuous {f : X → Y} (hf : Regular f) : Continuous f := by
  apply isTopologicalBasis_zariski.continuous_iff.mpr
  rintro _ ⟨p, rfl⟩
  exact zOpen_coord_ne_zero (hf.pull p)

theorem ZInducing.isInducing {f : X → Y} (hf : ZInducing f) : IsInducing f := by
  refine ⟨le_antisymm (continuous_iff_le_induced.mp hf.regular.continuous)
    (le_generateFrom ?_)⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, rfl⟩ := hf.surjective_pull p
  exact ⟨_, zOpen_coord_ne_zero q, rfl⟩

/-- On subsets the Zariski topology is the subspace topology. -/
theorem zariski_subtype {p : X → Prop} :
    zariski (Subtype p) = induced Subtype.val (zariski X) :=
  zInducing_subtype_val.isInducing.eq_induced

variable {u : Set Y}

theorem ZClosed.preimage {f : X → Y} (h : ZClosed u) (hf : Regular f) :
    ZClosed (f ⁻¹' u) :=
  h.isClosed.preimage hf.continuous

theorem ZOpen.preimage {f : X → Y} (h : ZOpen u) (hf : Regular f) :
    ZOpen (f ⁻¹' u) :=
  h.isOpen.preimage hf.continuous

theorem Regular.mapsTo_zClosure {f : X → Y} (hf : Regular f) (h : MapsTo f s u) :
    MapsTo f (zClosure s) (zClosure u) :=
  h.closure hf.continuous

theorem Regular.image_zClosure_subset {f : X → Y} (hf : Regular f) :
    f '' zClosure s ⊆ zClosure (f '' s) :=
  (hf.mapsTo_zClosure (mapsTo_image _ _)).image_subset

theorem Regular.zClosure_image_zClosure {f : X → Y} (hf : Regular f) :
    zClosure (f '' zClosure s) = zClosure (f '' s) :=
  Subset.antisymm (zClosure_minimal hf.image_zClosure_subset zClosed_zClosure)
    (zClosure_mono (image_mono subset_zClosure))

theorem ZInducing.zClosure_eq {f : X → Y} (hf : ZInducing f) :
    zClosure s = f ⁻¹' zClosure (f '' s) :=
  hf.isInducing.closure_eq_preimage_closure_image _

theorem ZInducing.zClosed_iff {f : X → Y} (hf : ZInducing f) :
    ZClosed s ↔ ∃ t, ZClosed t ∧ f ⁻¹' t = s :=
  hf.isInducing.isClosed_iff

theorem ZInducing.zOpen_iff {f : X → Y} (hf : ZInducing f) :
    ZOpen s ↔ ∃ t, ZOpen t ∧ f ⁻¹' t = s :=
  hf.isInducing.isOpen_iff

theorem ZClosed.image_val (hs : ZClosed s) {v : Set s} (hv : ZClosed v) :
    ZClosed (Subtype.val '' v) :=
  zInducing_subtype_val.isInducing.isClosedMap (by simpa using hs.isClosed) v hv

theorem zClosure_subtype {v : Set s} :
    zClosure v = Subtype.val ⁻¹' zClosure (Subtype.val '' v) :=
  zInducing_subtype_val.zClosure_eq

theorem zClosure_subtype_preimage (h : t ⊆ s) :
    zClosure ((Subtype.val : s → X) ⁻¹' t) = Subtype.val ⁻¹' zClosure t := by
  rw [zClosure_subtype, image_preimage_eq_of_subset (by simpa using h)]

theorem zClosure_eq_univ_subtype_iff {v : Set s} :
    zClosure v = univ ↔ s ⊆ zClosure (Subtype.val '' v) := by
  rw [zClosure_subtype, preimage_eq_univ_iff]
  simp

theorem Regular.injective_pull_iff {f : X → Y} (hf : Regular f) :
    Function.Injective hf.pull ↔ zClosure (range f) = univ := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hi
    apply eq_univ_of_forall
    intro y
    apply mem_zClosure_iff.mpr
    intro p hp
    have h := hi p (Subtype.ext (funext fun x => hp _ (mem_range_self x)))
    rw [h]
    rfl
  · intro hd p hp
    refine Subtype.ext (funext fun y => ?_)
    refine mem_zClosure_iff.mp (show y ∈ zClosure (range f) by rw [hd]; trivial) p ?_
    rintro _ ⟨x, rfl⟩
    exact congrFun (congrArg Subtype.val hp) x

/-! ## Products -/

theorem ZClosed.prod (hs : ZClosed s) (hu : ZClosed u) : ZClosed (s ×ˢ u) :=
  (hs.preimage regular_fst).inter (hu.preimage regular_snd)

theorem ZOpen.prod (hs : ZOpen s) (hu : ZOpen u) : ZOpen (s ×ˢ u) :=
  (hs.preimage regular_fst).inter (hu.preimage regular_snd)

theorem zClosure_prod : zClosure (s ×ˢ u) = zClosure s ×ˢ zClosure u := by
  refine Subset.antisymm (zClosure_minimal (prod_mono subset_zClosure subset_zClosure)
    (zClosed_zClosure.prod zClosed_zClosure)) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine zClosure_minimal ?_ (zClosed_zClosure.preimage
    (regular_id'.prodMk (regular_const (y := y)))) hx
  intro x' hx'
  exact ((regular_const (y := x')).prodMk regular_id').mapsTo_zClosure
    (u := s ×ˢ u) (fun _ hu => ⟨hx', hu⟩) hy

theorem ZOpen.image_fst {v : Set (X × Y)} (hv : ZOpen v) :
    ZOpen (Prod.fst '' v) := by
  have e : Prod.fst '' v = ⋃ y, (fun x => (x, y)) ⁻¹' v := by ext; simp
  rw [e]
  exact zOpen_iUnion fun _ => hv.preimage (regular_id'.prodMk regular_const)

theorem ZOpen.image_snd {v : Set (X × Y)} (hv : ZOpen v) :
    ZOpen (Prod.snd '' v) := by
  have e : Prod.snd '' v = ⋃ x, (fun y => (x, y)) ⁻¹' v := by ext; simp
  rw [e]
  exact zOpen_iUnion fun _ => hv.preimage (regular_const.prodMk regular_id')

/-! ## Equality loci -/

theorem Regular.zClosed_eq [ZSeparated Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) : ZClosed {x | f x = g x} := by
  have e : {x | f x = g x} =
      {x | ∀ p : coords Y, p.val (f x) - p.val (g x) = 0} :=
    Set.ext fun _ => ⟨fun h p => sub_eq_zero.mpr (congrArg p.val h),
      fun h => eq_of_coords fun p => sub_eq_zero.mp (h p)⟩
  rw [e]
  exact zClosed_setOf_forall fun p =>
    (((regular_coord p).comp hf).sub ((regular_coord p).comp hg)).zClosed_eq_zero

@[simp] theorem zClosed_singleton [ZSeparated X] : ZClosed ({x} : Set X) :=
  regular_id.zClosed_eq regular_const

instance [ZSeparated X] : T1Space X :=
  ⟨fun _ => zClosed_singleton⟩

theorem zClosed_of_finite [ZSeparated X] (hs : s.Finite) : ZClosed s :=
  hs.isClosed

theorem Regular.eqOn_zClosure [ZSeparated Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) (h : EqOn f g s) :
    EqOn f g (zClosure s) :=
  fun _ hx => zClosure_minimal (fun _ hy => h hy) (hf.zClosed_eq hg) hx

theorem Regular.ext_of_dense [ZSeparated Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) (hd : zClosure s = univ) (h : EqOn f g s) :
    f = g :=
  funext fun _ => hf.eqOn_zClosure hg h (by rw [hd]; trivial)

/-! ## Affine subspaces -/

theorem ZInducing.mem_zClosure_range_iff {f : X → Y}
    (hf : ZInducing f) {y : Y} :
    y ∈ zClosure (range f) ↔
      ∃ φ : coords X →ₐ[ℂ] ℂ, φ.comp hf.regular.pull = point y := by
  rw [mem_zClosure_iff]
  constructor
  · intro h
    refine ⟨_, AlgHom.liftOfSurjective_comp _ hf.surjective_pull _ ?_⟩
    intro p hp
    apply h p
    rintro _ ⟨x, rfl⟩
    exact congrFun (congrArg Subtype.val (show hf.regular.pull p = 0 from hp)) x
  · rintro ⟨φ, e⟩ p hp
    have h : hf.regular.pull p = 0 :=
      Subtype.ext (funext fun x => hp _ (mem_range_self x))
    change point y p = 0
    rw [← e, AlgHom.comp_apply, h, map_zero]

theorem ZInducing.zClosed_range [Affine X] [ZSeparated Y] {f : X → Y}
    (hf : ZInducing f) : ZClosed (range f) := by
  have e : zClosure (range f) = range f := by
    refine Subset.antisymm ?_ subset_zClosure
    intro y hy
    obtain ⟨φ, hφ⟩ := hf.mem_zClosure_range_iff.mp hy
    obtain ⟨x, rfl⟩ := point_surjective φ
    exact ⟨x, point_injective hφ⟩
  rw [← e]
  exact zClosed_zClosure

theorem ZInducing.zClosed_image [Affine X] [ZSeparated Y] {f : X → Y}
    (hf : ZInducing f) (hs : ZClosed s) : ZClosed (f '' s) :=
  hf.isInducing.isClosedMap hf.zClosed_range _ hs

theorem ZInducing.affine [Affine Y] {f : X → Y}
    (hf : ZInducing f) (hi : Function.Injective f) (hc : ZClosed (range f)) :
    Affine X := by
  have := hf.finiteType
  have := hf.regular.zSeparated hi
  apply affine_of_point_surjective
  intro φ
  obtain ⟨y, hy⟩ := point_surjective (φ.comp hf.regular.pull)
  have h := hf.mem_zClosure_range_iff.mpr ⟨φ, hy.symm⟩
  rw [hc.zClosure_eq] at h
  obtain ⟨x, rfl⟩ := h
  exact ⟨x, (AlgHom.cancel_right hf.surjective_pull).mp hy⟩

theorem ZClosed.affine [Affine X] (h : ZClosed s) : Affine s :=
  zInducing_subtype_val.affine Subtype.val_injective (by simpa using h)

theorem zClosed_of_affine [ZSeparated X] (s : Set X) [Affine s] : ZClosed s := by
  simpa using (zInducing_subtype_val (p := fun x => x ∈ s)).zClosed_range

theorem affine_iff_zClosed [Affine X] : Affine s ↔ ZClosed s :=
  ⟨fun _ => zClosed_of_affine s, ZClosed.affine⟩

instance [Affine X] (s : Set X) : Affine (zClosure s) :=
  zClosed_zClosure.affine

instance [Affine X] : Affine (univ : Set X) :=
  zClosed_univ.affine

theorem affine_iff_exists_closed_embedding :
    Affine X ↔ ∃ (n : ℕ) (f : X → Fin n → ℂ),
      ZInducing f ∧ Function.Injective f ∧ ZClosed (range f) := by
  constructor
  · intro _
    obtain ⟨n, f, hf⟩ := exists_zInducing_fin X
    exact ⟨n, f, hf, hf.injective, hf.zClosed_range⟩
  · rintro ⟨_, _, hf, hi, hc⟩
    exact hf.affine hi hc

instance [Monoid X] [RegularMul X] [Affine X] : Affine Xˣ := by
  apply zInducing_units.affine
  · exact fun _ _ h => Units.ext (congrArg Prod.fst h)
  · have e : range (fun x : Xˣ => ((x : X), (↑(x⁻¹) : X))) =
        {p | p.1 * p.2 = 1} ∩ {p | p.2 * p.1 = 1} := by
      ext p
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.val_inv, x.inv_val⟩
      · exact fun h => ⟨⟨p.1, p.2, h.1, h.2⟩, rfl⟩
    rw [e]
    exact (regular_mul.zClosed_eq regular_const).inter
      ((regular_snd.mul regular_fst).zClosed_eq regular_const)

/-! ## Inducing maps with dense range -/

/-- A dense inducing map gives an isomorphism on coordinates. -/
def ZInducing.coordsEquiv {f : X → Y} (hf : ZInducing f) (hd : zClosure (range f) = univ) :
    coords Y ≃ₐ[ℂ] coords X :=
  AlgEquiv.ofBijective hf.regular.pull ⟨hf.regular.injective_pull_iff.mpr hd, hf.surjective_pull⟩

theorem ZInducing.exists_extension {Z : Type} [Preaffine Z] [Affine Z]
    {f : X → Y} (hf : ZInducing f) (hd : zClosure (range f) = univ)
    {g : X → Z} (hg : Regular g) :
    ∃ h : Y → Z, Regular h ∧ h ∘ f = g := by
  let e := hf.coordsEquiv hd
  obtain ⟨h, hh, he⟩ := exists_regular_pull (e.symm.toAlgHom.comp hg.pull)
  refine ⟨h, hh, (hh.comp hf.regular).ext_of_pull hg ?_⟩
  rw [Regular.pull_comp hh hf.regular, he]
  exact AlgHom.ext fun _ => e.apply_symm_apply _

theorem zClosure_range_inclusion (h : s ⊆ t) :
    zClosure (range (inclusion h)) = Subtype.val ⁻¹' zClosure s := by
  rw [range_inclusion]
  exact zClosure_subtype_preimage h

theorem zClosure_range_inclusion_eq_univ (h : s ⊆ t) (h' : t ⊆ zClosure s) :
    zClosure (range (inclusion h)) = univ := by
  rw [zClosure_range_inclusion]
  exact eq_univ_of_forall fun x => h' x.prop

/-- Restriction from the closure gives an isomorphism on coordinates. -/
def coordsZClosureEquiv (s : Set X) : coords (zClosure s) ≃ₐ[ℂ] coords s :=
  (zInducing_inclusion subset_zClosure).coordsEquiv
    (zClosure_range_inclusion_eq_univ _ (Subset.refl _))

@[simp] theorem coordsZClosureEquiv_apply (f : coords (zClosure s)) (x : s) :
    (coordsZClosureEquiv s f).val x = f.val (inclusion subset_zClosure x) := rfl

theorem Regular.exists_extension_zClosure [Affine Y] {f : s → Y} (hf : Regular f) :
    ∃ g : zClosure s → Y, Regular g ∧ g ∘ inclusion subset_zClosure = f :=
  (zInducing_inclusion subset_zClosure).exists_extension
    (zClosure_range_inclusion_eq_univ _ (Subset.refl _)) hf

/-! ## Fields of definition -/

variable [HasSigma X]
variable {K L : Type} [Field K] [Field L] [Algebra K ℂ] [Algebra L ℂ]

theorem zClosed_zClosureOver : ZClosed (zClosureOver K s) := zClosed_zClosure

instance [Affine X] (K : Type) [Field K] [Algebra K ℂ] (s : Set X) :
    Affine (zClosureOver K s) :=
  zClosed_zClosureOver.affine

theorem twist_mem_zClosureOver {σ : GalC} (h : Fixes σ K) (hx : x ∈ s) :
    twist σ x ∈ zClosureOver K s :=
  subset_zClosure (mem_iUnion₂.mpr ⟨σ, h, x, hx, rfl⟩)

theorem subset_zClosureOver : s ⊆ zClosureOver K s := by
  intro x hx
  simpa only [twist_refl] using twist_mem_zClosureOver (Fixes.refl K) hx

theorem zClosure_subset_zClosureOver : zClosure s ⊆ zClosureOver K s :=
  zClosure_minimal subset_zClosureOver zClosed_zClosureOver

theorem zClosureOver_minimal (h : s ⊆ t) (hc : ZClosed t) (hd : DefinedOver K t) :
    zClosureOver K s ⊆ t :=
  zClosure_minimal (iUnion₂_subset fun σ hσ => image_subset_iff.mpr fun _ hx =>
    hd σ hσ (h hx)) hc

theorem zClosureOver_mono (h : s ⊆ t) : zClosureOver K s ⊆ zClosureOver K t :=
  zClosure_mono (iUnion_mono fun _ => iUnion_mono fun _ => image_mono h)

theorem DefinedOver.zClosureOver_eq (hs : DefinedOver K s) :
    zClosureOver K s = zClosure s :=
  Subset.antisymm (zClosure_mono (iUnion₂_subset fun σ hσ => (hs σ hσ).image_subset))
    zClosure_subset_zClosureOver

theorem ZClosed.zClosureOver_eq (hs : ZClosed s) (hd : DefinedOver K s) :
    zClosureOver K s = s :=
  hd.zClosureOver_eq.trans hs.zClosure_eq

@[simp] theorem zClosureOver_complex : zClosureOver ℂ s = zClosure s :=
  (definedOver_complex s).zClosureOver_eq

@[simp] theorem zClosureOver_univ : zClosureOver K (univ : Set X) = univ :=
  zClosed_univ.zClosureOver_eq definedOver_univ

@[simp] theorem zClosureOver_empty : zClosureOver K (∅ : Set X) = ∅ :=
  zClosed_empty.zClosureOver_eq definedOver_empty

@[simp] theorem zClosure_zClosureOver : zClosure (zClosureOver K s) = zClosureOver K s :=
  zClosed_zClosureOver.zClosure_eq

theorem zClosureOver_anti_of_fixes (h : ∀ σ : GalC, Fixes σ L → Fixes σ K) :
    zClosureOver L s ⊆ zClosureOver K s :=
  zClosure_mono (iUnion_mono fun σ => iUnion_subset fun hσ => subset_iUnion
    (fun _ => twist σ '' s) (h σ hσ))

theorem zClosureOver_anti_range
    (h : range (algebraMap K ℂ) ⊆ range (algebraMap L ℂ)) :
    zClosureOver L s ⊆ zClosureOver K s :=
  zClosureOver_anti_of_fixes fun _ hσ => hσ.of_range_subset h

theorem zClosureOver_anti [Algebra K L] [IsScalarTower K L ℂ] :
    zClosureOver L s ⊆ zClosureOver K s :=
  zClosureOver_anti_of_fixes fun _ hσ => hσ.of_tower K

theorem Regular.mapsTo_zClosureOver [HasSigma Y] {f : X → Y}
    (hf : Regular f) (he : EquivariantOver K f) (h : MapsTo f s u) :
    MapsTo f (zClosureOver K s) (zClosureOver K u) := by
  apply hf.mapsTo_zClosure
  intro x hx
  obtain ⟨σ, hσ, y, hy, rfl⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨σ, hσ, _, h hy, he σ hσ y⟩

theorem Regular.mapsTo_zClosureOver_on [HasSigma Y] {v : Set t} {f : t → Y}
    (hf : Regular f) (he : RationalOn K f) (ht : DefinedOver K t)
    (h : MapsTo f v u) :
    MapsTo f (Subtype.val ⁻¹' zClosureOver K (Subtype.val '' v)) (zClosureOver K u) := by
  let w := ⋃ σ : GalC, ⋃ (_ : Fixes σ K), twist σ '' (Subtype.val '' v)
  have hw : w ⊆ t := by
    intro x hx
    obtain ⟨σ, hσ, _, ⟨y, -, rfl⟩, rfl⟩ := mem_iUnion₂.mp hx
    exact ht σ hσ y.prop
  change MapsTo f (Subtype.val ⁻¹' zClosure w) _
  rw [← zClosure_subtype_preimage hw]
  apply hf.mapsTo_zClosure
  intro x hx
  obtain ⟨σ, hσ, _, ⟨y, hy, rfl⟩, e⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨σ, hσ, _, h hy, he.twist_eq hσ e⟩

variable [RationalFrame X]

theorem zariski_continuous_twist (σ : GalC) : Continuous (twist σ : X → X) := by
  apply isTopologicalBasis_zariski.continuous_iff.mpr
  rintro _ ⟨p, rfl⟩
  have e : twist σ ⁻¹' {x | p.val x ≠ 0} =
      {x | σ.symm (p.val (twist σ x)) ≠ 0} := by ext; simp
  rw [e]
  exact ((regular_coord p).conjugate_scalar σ.symm).zOpen_ne_zero

/-- The permutation induced by an automorphism is a
homeomorphism for the Zariski topology. -/
def zariskiTwist (σ : GalC) : X ≃ₜ X where
  toEquiv := twistEquiv σ
  continuous_toFun := zariski_continuous_twist σ
  continuous_invFun := zariski_continuous_twist σ.symm

@[simp] theorem zariskiTwist_apply (σ : GalC) (x : X) : zariskiTwist σ x = twist σ x := rfl

theorem ZClosed.image_twist (hs : ZClosed s) (σ : GalC) : ZClosed (twist σ '' s) :=
  (zariskiTwist σ).isClosedMap s hs

theorem image_twist_zClosure (σ : GalC) : twist σ '' zClosure s = zClosure (twist σ '' s) :=
  (zariskiTwist σ).image_closure s

theorem DefinedOver.zClosure (hs : DefinedOver K s) : DefinedOver K (zClosure s) :=
  fun σ h => (hs σ h).closure (zariski_continuous_twist _)

theorem definedOver_zClosureOver : DefinedOver K (zClosureOver K s) := by
  apply DefinedOver.zClosure
  intro σ hσ x hx
  obtain ⟨τ, hτ, y, hy, rfl⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨_, hτ.trans hσ, y, hy, twist_trans _ _ _⟩

@[simp] theorem zClosureOver_zClosureOver :
    zClosureOver K (zClosureOver K s) = zClosureOver K s :=
  zClosed_zClosureOver.zClosureOver_eq definedOver_zClosureOver

@[simp] theorem zClosureOver_zClosure : zClosureOver K (zClosure s) = zClosureOver K s :=
  Subset.antisymm
    (zClosureOver_minimal zClosure_subset_zClosureOver zClosed_zClosureOver
      definedOver_zClosureOver)
    (zClosureOver_mono subset_zClosure)

theorem zClosureOver_singleton_eq_of_twist {σ : GalC} (h : Fixes σ K) :
    zClosureOver K {twist σ x} = zClosureOver K {x} := by
  apply Subset.antisymm <;>
    apply zClosureOver_minimal _ zClosed_zClosureOver definedOver_zClosureOver <;>
    apply singleton_subset_iff.mpr
  · exact twist_mem_zClosureOver h (mem_singleton _)
  · simpa only [twist_symm_twist] using twist_mem_zClosureOver h.symm (mem_singleton (twist σ x))

end OAI.NumberTheory.Transcendence.Groups
