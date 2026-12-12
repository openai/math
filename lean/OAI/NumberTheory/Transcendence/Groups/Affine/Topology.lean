module
public import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
public import Mathlib.Topology.NoetherianSpace

/-!
# Zariski topology: ideals and irreducible components

* Vanishing ideals, zero loci, Noetherianity.
* Irreducibility and connectedness.
* Irreducible components and constructible sets.

We develop here results not needing the Nullstellensatz. In particular, many
arguments just use topology, and apply to preaffine spaces without any
finiteness assumptions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set Topology TopologicalSpace

attribute [local instance high] zariski

variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {s t u : Set X} {x : X}

/-! ## Vanishing ideals -/

instance : IsReduced (coords X) := by
  constructor
  rintro f ⟨n, hn⟩
  refine Subtype.ext (funext fun x => ?_)
  change point x f = 0
  exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hn, map_zero]⟩

/-- Restriction of coordinate functions to a subspace. -/
def coordsRestrict (s : Set X) : coords X →ₐ[ℂ] coords s := regular_subtype_val.pull

@[simp] theorem coordsRestrict_apply (f : coords X) (x : s) :
    (coordsRestrict s f).val x = f.val x.val := rfl

theorem coordsRestrict_surjective (s : Set X) : Function.Surjective (coordsRestrict s) :=
  zInducing_subtype_val.surjective_pull

/-- The ideal of functions vanishing on a set. -/
def vanishingIdeal (s : Set X) : Ideal (coords X) := RingHom.ker (coordsRestrict s)

theorem mem_vanishingIdeal {f : coords X} :
    f ∈ vanishingIdeal s ↔ ∀ x ∈ s, f.val x = 0 :=
  ⟨fun h x hx => congrFun (congrArg Subtype.val (show coordsRestrict s f = 0 from h)) ⟨x, hx⟩,
    fun h => Subtype.ext (funext fun x => h x.val x.prop)⟩

theorem vanishingIdeal_anti (h : s ⊆ t) : vanishingIdeal t ≤ vanishingIdeal s :=
  fun _ hf => mem_vanishingIdeal.mpr fun x hx => mem_vanishingIdeal.mp hf x (h hx)

theorem isRadical_vanishingIdeal (s : Set X) : (vanishingIdeal s).IsRadical :=
  Ideal.isRadical_bot.comap (coordsRestrict s)

theorem vanishingIdeal_singleton (x : X) :
    vanishingIdeal {x} = RingHom.ker (point x) := by
  ext
  simp [mem_vanishingIdeal, RingHom.mem_ker]

@[simp] theorem vanishingIdeal_univ : vanishingIdeal (univ : Set X) = ⊥ :=
  eq_bot_iff.mpr fun _ hf =>
    Subtype.ext (funext fun x => mem_vanishingIdeal.mp hf x (mem_univ _))

@[simp] theorem vanishingIdeal_eq_top_iff : vanishingIdeal s = ⊤ ↔ s = ∅ := by
  rw [Ideal.eq_top_iff_one, mem_vanishingIdeal, eq_empty_iff_forall_notMem]
  simp

@[simp] theorem vanishingIdeal_empty : vanishingIdeal (∅ : Set X) = ⊤ :=
  vanishingIdeal_eq_top_iff.mpr rfl

theorem vanishingIdeal_union :
    vanishingIdeal (s ∪ t) = vanishingIdeal s ⊓ vanishingIdeal t := by
  ext
  simp [or_imp, forall_and, mem_vanishingIdeal]

@[simp] theorem vanishingIdeal_zClosure : vanishingIdeal (zClosure s) = vanishingIdeal s :=
  le_antisymm (vanishingIdeal_anti subset_zClosure) fun f hf =>
    mem_vanishingIdeal.mpr fun _ hx => mem_zClosure_iff.mp hx f (mem_vanishingIdeal.mp hf)

theorem Regular.vanishingIdeal_image {f : X → Y} (hf : Regular f) (s : Set X) :
    vanishingIdeal (f '' s) = (vanishingIdeal s).comap hf.pull := by
  ext
  simp [mem_vanishingIdeal]

theorem Regular.vanishingIdeal_range {f : X → Y} (hf : Regular f) :
    vanishingIdeal (range f) = RingHom.ker hf.pull := by
  rw [← image_univ, hf.vanishingIdeal_image, vanishingIdeal_univ]
  rfl

/-- Coordinates of a subspace are the quotient by the vanishing ideal. -/
def quotientVanishingIdealEquiv (s : Set X) :
    ((coords X) ⧸ vanishingIdeal s) ≃ₐ[ℂ] coords s :=
  Ideal.quotientKerAlgEquivOfSurjective (coordsRestrict_surjective s)

@[simp] theorem quotientVanishingIdealEquiv_mk (s : Set X) (f : coords X) :
    quotientVanishingIdealEquiv s (Ideal.Quotient.mk _ f) = coordsRestrict s f :=
  rfl

/-! ## Zero loci -/

/-- Zero locus of an ideal. -/
def zeroLocus (I : Ideal (coords X)) : Set X := {x | ∀ f ∈ I, f.val x = 0}

variable {I J : Ideal (coords X)}

theorem mem_zeroLocus : x ∈ zeroLocus I ↔ ∀ f ∈ I, f.val x = 0 := .rfl

theorem mem_zeroLocus_iff : x ∈ zeroLocus I ↔ I ≤ RingHom.ker (point x) := .rfl

theorem zClosed_zeroLocus : ZClosed (zeroLocus I) :=
  zClosed_setOf_forall fun f => zClosed_setOf_forall fun _ => zClosed_coord_eq_zero f

instance [Affine X] (I : Ideal (coords X)) : Affine (zeroLocus I) :=
  zClosed_zeroLocus.affine

theorem zeroLocus_anti (h : I ≤ J) : zeroLocus J ⊆ zeroLocus I :=
  fun _ hx f hf => hx f (h hf)

theorem le_vanishingIdeal_iff : I ≤ vanishingIdeal s ↔ s ⊆ zeroLocus I :=
  ⟨fun h x hx _ hf => mem_vanishingIdeal.mp (h hf) x hx,
    fun h f hf => mem_vanishingIdeal.mpr fun _ hx => h hx f hf⟩

@[simp] theorem zeroLocus_vanishingIdeal : zeroLocus (vanishingIdeal s) = zClosure s := by
  ext
  simp only [mem_zeroLocus, mem_vanishingIdeal, mem_zClosure_iff]

theorem vanishingIdeal_le_iff : vanishingIdeal s ≤ vanishingIdeal t ↔ t ⊆ zClosure s := by
  rw [le_vanishingIdeal_iff, zeroLocus_vanishingIdeal]

@[simp] theorem zeroLocus_bot : zeroLocus (⊥ : Ideal (coords X)) = univ :=
  eq_univ_of_forall fun _ => mem_zeroLocus_iff.mpr bot_le

@[simp] theorem zeroLocus_top : zeroLocus (⊤ : Ideal (coords X)) = ∅ := by
  rw [← vanishingIdeal_empty, zeroLocus_vanishingIdeal, zClosure_empty]

theorem vanishingIdeal_eq_bot_iff : vanishingIdeal s = ⊥ ↔ zClosure s = univ := by
  rw [eq_bot_iff, ← vanishingIdeal_univ, vanishingIdeal_le_iff, univ_subset_iff]

theorem zeroLocus_sup : zeroLocus (I ⊔ J) = zeroLocus I ∩ zeroLocus J := by
  ext
  simp [mem_zeroLocus_iff]

@[simp] theorem zeroLocus_radical : zeroLocus I.radical = zeroLocus I :=
  Subset.antisymm (zeroLocus_anti Ideal.le_radical)
    (le_vanishingIdeal_iff.mp ((Ideal.radical_mono (le_vanishingIdeal_iff.mpr (Subset.refl _))).trans
      (le_of_eq (isRadical_vanishingIdeal _).radical)))

theorem zeroLocus_span (S : Set (coords X)) :
    zeroLocus (Ideal.span S) = {x | ∀ f ∈ S, f.val x = 0} :=
  Set.ext fun _ => mem_zeroLocus_iff.trans Ideal.span_le

theorem Regular.zeroLocus_map {f : Y → X} (hf : Regular f) (I : Ideal (coords X)) :
    zeroLocus (I.map hf.pull) = f ⁻¹' zeroLocus I :=
  Set.ext fun _ => mem_zeroLocus_iff.trans Ideal.map_le_iff_le_comap

/-! ## Noetherianity -/

theorem ZClosed.vanishingIdeal_lt (hs : ZClosed s) (h : s ⊂ t) :
    vanishingIdeal t < vanishingIdeal s :=
  lt_of_le_not_ge (vanishingIdeal_anti h.1) (by
    rw [vanishingIdeal_le_iff, hs.zClosure_eq]
    exact h.2)

instance [ZFiniteType X] : NoetherianSpace X :=
  ((noetherianSpace_TFAE X).out 1 2).mpr <|
    StrictAnti.wellFoundedLT (f := fun s : Closeds X => vanishingIdeal (s : Set X))
      (fun s _ h => ZClosed.vanishingIdeal_lt s.isClosed h)

section

variable [ZFiniteType X]

theorem isCompact_zariski (s : Set X) : IsCompact s :=
  noetherianSpace_iff_isCompact.mp inferInstance s

theorem ZClosed.induction {P : Set X → Prop} (hs : ZClosed s)
    (step : ∀ s, ZClosed s → (∀ t, ZClosed t → t ⊂ s → P t) → P s) :
    P s := by
  let S : Closeds X := ⟨s, hs⟩
  exact wellFounded_lt.induction (C := fun s : Closeds X => P s) S fun t ih =>
    step t t.isClosed (fun u hu => ih ⟨u, hu⟩)

theorem exists_minimal_zClosed {ι : Sort*} [Nonempty ι] {f : ι → Set X}
    (hf : ∀ i, ZClosed (f i)) :
    ∃ i, ∀ j, f j ⊆ f i → f i ⊆ f j := by
  let g (i : ι) : Closeds X := ⟨f i, hf i⟩
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := wellFounded_lt.has_min (range g) (range_nonempty g)
  exact ⟨i, fun j hj => of_not_not fun hj' => h (g j) (mem_range_self j) ⟨hj, hj'⟩⟩

theorem exists_least_zClosed {ι : Sort*} [Nonempty ι] {f : ι → Set X}
    (hf : ∀ i, ZClosed (f i)) (h : Directed (· ⊇ ·) f) :
    ∃ i, ∀ j, f i ⊆ f j := by
  obtain ⟨i, hi⟩ := exists_minimal_zClosed hf
  refine ⟨i, fun j => ?_⟩
  obtain ⟨k, hk, hk'⟩ := h i j
  exact (hi k hk).trans hk'

theorem exists_finite_iInter_zClosed {ι : Type*} {f : ι → Set X}
    (hf : ∀ i, ZClosed (f i)) :
    ∃ t : Finset ι, (⋂ i ∈ t, f i) = ⋂ i, f i := by
  obtain ⟨t, ht⟩ := (isCompact_zariski (⋂ i, f i)ᶜ).elim_finite_subfamily_closed f hf
    (disjoint_compl_left)
  refine ⟨t, Subset.antisymm ?_ (subset_iInter₂ fun i _ => iInter_subset f i)⟩
  intro x hx
  by_contra hx'
  exact Set.disjoint_left.mp ht hx' hx

theorem ZClosed.finite_equations (hs : ZClosed s) :
    ∃ t : Finset (coords X), s = {x | ∀ f ∈ t, f.val x = 0} := by
  obtain ⟨t, ht⟩ := Ideal.fg_of_isNoetherianRing (vanishingIdeal s)
  change Ideal.span (t : Set (coords X)) = vanishingIdeal s at ht
  refine ⟨t, (hs.zClosure_eq).symm.trans ?_⟩
  rw [← zeroLocus_vanishingIdeal, ← ht, zeroLocus_span]
  rfl

end

/-! ## Connectedness -/

theorem ZConnected.isConnected (h : ZConnected s) : IsConnected s := h

theorem ZConnected.nonempty (h : ZConnected s) : s.Nonempty := h.isConnected.nonempty

theorem ZConnected.image (h : ZConnected s) {f : X → Y} (hf : Regular f) :
    ZConnected (f '' s) :=
  h.isConnected.image f hf.continuous.continuousOn

theorem ZConnected.zClosure (h : ZConnected s) : ZConnected (zClosure s) :=
  h.isConnected.closure

theorem ZInducing.zConnected_image {f : X → Y} (hf : ZInducing f) :
    ZConnected (f '' s) ↔ ZConnected s :=
  ⟨fun h => ⟨image_nonempty.mp h.nonempty,
      hf.isInducing.isPreconnected_image.mp h.isConnected.isPreconnected⟩,
    fun h => h.image hf.regular⟩

theorem ZConnected.prod {t : Set Y} (hs : ZConnected s) (ht : ZConnected t) :
    ZConnected (s ×ˢ t) := by
  refine ⟨hs.nonempty.prod ht.nonempty, isPreconnected_of_forall_pair ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩
  refine ⟨(fun a => (a, y)) '' s ∪ (fun b => (x', b)) '' t, ?_,
    Or.inl ⟨_, hx, rfl⟩, Or.inr ⟨_, hy', rfl⟩, ?_⟩
  · exact union_subset (image_subset_iff.mpr fun _ ha => ⟨ha, hy⟩)
      (image_subset_iff.mpr fun _ hb => ⟨hx', hb⟩)
  · refine IsPreconnected.union (x', y) ⟨_, hx', rfl⟩ ⟨_, hy, rfl⟩ ?_ ?_
    · exact (hs.image (regular_id'.prodMk regular_const)).isConnected.isPreconnected
    · exact (ht.image (regular_const.prodMk regular_id')).isConnected.isPreconnected

/-! ## Irreducibility -/

theorem ZIrreducible.isIrreducible (h : ZIrreducible s) : IsIrreducible s := h

theorem ZIrreducible.nonempty (h : ZIrreducible s) : s.Nonempty := h.isIrreducible.nonempty

theorem ZIrreducible.zConnected (h : ZIrreducible s) : ZConnected s :=
  h.isIrreducible.isConnected

theorem ZIrreducible.image (h : ZIrreducible s) {f : X → Y} (hf : Regular f) :
    ZIrreducible (f '' s) :=
  h.isIrreducible.image f hf.continuous.continuousOn

@[simp] theorem zIrreducible_zClosure_iff :
    ZIrreducible (zClosure s) ↔ ZIrreducible s :=
  isIrreducible_iff_closure

theorem ZIrreducible.zClosure (h : ZIrreducible s) : ZIrreducible (zClosure s) :=
  zIrreducible_zClosure_iff.mpr h

@[simp] theorem zIrreducible_singleton : ZIrreducible ({x} : Set X) :=
  isIrreducible_singleton

theorem ZIrreducible.nonempty_inter (hs : ZIrreducible s) (ht : ZOpen t) (hu : ZOpen u)
    (h : (s ∩ t).Nonempty) (h' : (s ∩ u).Nonempty) :
    (s ∩ (t ∩ u)).Nonempty :=
  hs.isIrreducible.isPreirreducible t u ht hu h h'

theorem ZIrreducible.zClosure_inter (hs : ZIrreducible s) (ht : ZOpen t)
    (h : (s ∩ t).Nonempty) :
    Groups.zClosure (s ∩ t) = Groups.zClosure s :=
  Subset.antisymm (zClosure_mono inter_subset_left)
    (zClosure_minimal
      (subset_closure_inter_of_isPreirreducible_of_isOpen
        hs.isIrreducible.isPreirreducible ht h) zClosed_zClosure)

theorem ZIrreducible.inter (hs : ZIrreducible s) (ht : ZOpen t)
    (h : (s ∩ t).Nonempty) : ZIrreducible (s ∩ t) := by
  rwa [← zIrreducible_zClosure_iff, hs.zClosure_inter ht h, zIrreducible_zClosure_iff]

theorem zIrreducible_iff_union :
    ZIrreducible s ↔ s.Nonempty ∧
      ∀ t u : Set X, ZClosed t → ZClosed u → s ⊆ t ∪ u → s ⊆ t ∨ s ⊆ u :=
  and_congr_right' isPreirreducible_iff_isClosed_union_isClosed

theorem ZIrreducible.subset_union (hs : ZIrreducible s) (ht : ZClosed t) (hu : ZClosed u)
    (h : s ⊆ t ∪ u) : s ⊆ t ∨ s ⊆ u :=
  (zIrreducible_iff_union.mp hs).2 t u ht hu h

theorem ZIrreducible.subset_sUnion (hs : ZIrreducible s) {S : Set (Set X)} (hf : S.Finite)
    (hS : ∀ t ∈ S, ZClosed t) (h : s ⊆ ⋃₀ S) : ∃ t ∈ S, s ⊆ t := by
  simpa using isIrreducible_iff_sUnion_isClosed.mp hs hf.toFinset
    (fun t ht => hS t (by simpa using ht)) (by simpa using h)

theorem ZIrreducible.subset_iUnion (hs : ZIrreducible s)
    {ι : Type*} [Finite ι] {S : ι → Set X} (hS : ∀ i, ZClosed (S i))
    (h : s ⊆ ⋃ i, S i) : ∃ i, s ⊆ S i := by
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hs.subset_sUnion (finite_range S)
    (by rintro _ ⟨i, rfl⟩; exact hS i) h
  exact ⟨i, hi⟩

theorem ZInducing.zIrreducible_image {f : X → Y} (hf : ZInducing f) :
    ZIrreducible (f '' s) ↔ ZIrreducible s := by
  refine ⟨fun hs => zIrreducible_iff_union.mpr ⟨image_nonempty.mp hs.nonempty, ?_⟩,
    fun hs => hs.image hf.regular⟩
  intro t u ht hu h
  obtain ⟨t, ht', rfl⟩ := hf.zClosed_iff.mp ht
  obtain ⟨u, hu', rfl⟩ := hf.zClosed_iff.mp hu
  exact (hs.subset_union ht' hu' (image_subset_iff.mpr h)).imp
    image_subset_iff.mp image_subset_iff.mp

theorem zIrreducible_univ_subtype_iff :
    ZIrreducible (univ : Set s) ↔ ZIrreducible s := by
  rw [← zInducing_subtype_val.zIrreducible_image, image_univ, Subtype.range_val]

theorem ZIrreducible.prod {t : Set Y} (hs : ZIrreducible s) (ht : ZIrreducible t) :
    ZIrreducible (s ×ˢ t) := by
  refine ⟨hs.nonempty.prod ht.nonempty, ?_⟩
  rintro u v (hu : ZOpen u) (hv : ZOpen v)
    ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ ⟨⟨x', y'⟩, ⟨hx', hy'⟩, h'⟩
  obtain ⟨a, ha, hay, hay'⟩ := hs.nonempty_inter
    (hu.preimage (regular_id'.prodMk (regular_const (y := y))))
    (hv.preimage (regular_id'.prodMk (regular_const (y := y'))))
    ⟨x, hx, h⟩ ⟨x', hx', h'⟩
  obtain ⟨b, hb, hab, hab'⟩ := ht.nonempty_inter
    (hu.preimage ((regular_const (y := a)).prodMk regular_id'))
    (hv.preimage ((regular_const (y := a)).prodMk regular_id'))
    ⟨y, hy, hay⟩ ⟨y', hy', hay'⟩
  exact ⟨(a, b), ⟨ha, hb⟩, hab, hab'⟩

theorem ZIrreducible.image_twist [HasSigma X] [RationalFrame X]
    (hs : ZIrreducible s) (σ : GalC) : ZIrreducible (twist σ '' s) :=
  hs.isIrreducible.image _ (zariski_continuous_twist σ).continuousOn

/-! ## Prime ideals -/

theorem zIrreducible_iff_isPrime :
    ZIrreducible s ↔ (vanishingIdeal s).IsPrime := by
  constructor
  · intro hs
    refine ⟨mt vanishingIdeal_eq_top_iff.mp hs.nonempty.ne_empty, ?_⟩
    intro f g h
    rw [mem_vanishingIdeal, mem_vanishingIdeal]
    rcases hs.subset_union (zClosed_coord_eq_zero f) (zClosed_coord_eq_zero g)
      (fun x hx => mul_eq_zero.mp (mem_vanishingIdeal.mp h x hx)) with hf|hg
    · exact .inl fun _ hx => hf hx
    · exact .inr fun _ hx => hg hx
  · intro hs
    refine ⟨nonempty_iff_ne_empty.mpr (mt vanishingIdeal_eq_top_iff.mpr hs.ne_top), ?_⟩
    rintro u v (hu : ZOpen u) (hv : ZOpen v) ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
    obtain ⟨f, hfx, hf⟩ := hu.exists_coord hx'
    obtain ⟨g, hgy, hg⟩ := hv.exists_coord hy'
    have hfg : f * g ∉ vanishingIdeal s := fun h =>
      (hs.mem_or_mem h).elim (fun h => hfx (mem_vanishingIdeal.mp h _ hx))
        (fun h => hgy (mem_vanishingIdeal.mp h _ hy))
    rw [mem_vanishingIdeal] at hfg
    push Not at hfg
    obtain ⟨z, hz, he⟩ := hfg
    obtain ⟨hfz, hgz⟩ := mul_ne_zero_iff.mp (show f.val z * g.val z ≠ 0 from he)
    exact ⟨z, hz, hf hfz, hg hgz⟩

theorem zIrreducible_iff_isDomain :
    ZIrreducible s ↔ IsDomain (coords s) := by
  rw [zIrreducible_iff_isPrime, ← Ideal.Quotient.isDomain_iff_prime]
  exact (quotientVanishingIdealEquiv s).toMulEquiv.isDomain_iff

theorem ZIrreducible.isDomain (hs : ZIrreducible s) : IsDomain (coords s) :=
  zIrreducible_iff_isDomain.mp hs

/-- Restricting to univ gives an equivalence on coordinates. -/
def coordsUnivEquiv (X : Type) [Preaffine X] :
    coords X ≃ₐ[ℂ] coords (univ : Set X) :=
  zInducing_subtype_val.coordsEquiv (by simp)

theorem zIrreducible_univ_iff_isDomain :
    ZIrreducible (univ : Set X) ↔ IsDomain (coords X) :=
  zIrreducible_iff_isDomain.trans (coordsUnivEquiv X).toMulEquiv.isDomain_iff.symm

theorem zIrreducible_univ_complex : ZIrreducible (univ : Set ℂ) :=
  zIrreducible_univ_iff_isDomain.mpr
    (polyEquivCoords.toMulEquiv.isDomain_iff.mp inferInstance)

theorem zIrreducible_univ_pi_complex {ι : Type} : ZIrreducible (univ : Set (ι → ℂ)) :=
  zIrreducible_univ_iff_isDomain.mpr
    ((mvPolyEquivCoords ι).toMulEquiv.isDomain_iff.mp inferInstance)

theorem Regular.zIrreducible_of_dense_image {f : X → Y} (hf : Regular f)
    (hs : ZIrreducible s) {t : Set Y} (h : MapsTo f s t) (hd : t ⊆ zClosure (f '' s)) :
    ZIrreducible t := by
  have e : zClosure t = zClosure (f '' s) :=
    Subset.antisymm (zClosure_minimal hd zClosed_zClosure) (zClosure_mono h.image_subset)
  rw [← zIrreducible_zClosure_iff, e, zIrreducible_zClosure_iff]
  exact hs.image hf

theorem zIrreducible_univ_matrix {m n : Type} :
    ZIrreducible (univ : Set (Matrix m n ℂ)) := by
  let f (x : m × n → ℂ) : Matrix m n ℂ := Matrix.of fun i j => x (i, j)
  have hs : Function.Surjective f := fun y => ⟨fun ij => y ij.1 ij.2, rfl⟩
  have hr : Regular f := regular_matrix (fun i j => regular_apply (i, j))
  rw [← hs.range_eq, ← image_univ]
  exact zIrreducible_univ_pi_complex.image hr

/-! ## Components -/

/-- Irreducible component of a subset. -/
structure ZIsComponent (t s : Set X) : Prop where
  irreducible : ZIrreducible t
  subset : t ⊆ s
  maximal : ∀ ⦃u⦄, ZIrreducible u → u ⊆ s → t ⊆ u → u ⊆ t

theorem ZIsComponent.eq (ht : ZIsComponent t s) (hu : ZIrreducible u)
    (hu' : u ⊆ s) (h : t ⊆ u) : t = u :=
  h.antisymm (ht.maximal hu hu' h)

/-- The set of components. -/
def zComponents (s : Set X) : Set (Set X) := {t | ZIsComponent t s}

theorem mem_zComponents : t ∈ zComponents s ↔ ZIsComponent t s := .rfl

theorem ZIsComponent.zClosed (h : ZIsComponent t s) (hs : ZClosed s) : ZClosed t := by
  rw [h.eq h.irreducible.zClosure (zClosure_minimal h.subset hs) subset_zClosure]
  exact zClosed_zClosure

theorem zComponents_univ :
    zComponents (univ : Set X) = irreducibleComponents X :=
  Set.ext fun _ => mem_zComponents.trans
    ⟨fun h => ⟨h.irreducible, fun _ hu => h.maximal hu (subset_univ _)⟩,
      fun h => ⟨h.1, subset_univ _, fun _ hu _ => h.2 hu⟩⟩

theorem zIsComponent_image_val {u : Set s}
    (hu : u ∈ irreducibleComponents s) :
    ZIsComponent (Subtype.val '' u) s := by
  refine ⟨ZIrreducible.image hu.1 regular_subtype_val,
    image_subset_iff.mpr (fun x _ => x.prop), ?_⟩
  intro t ht hts h
  have e : (Subtype.val : s → X) '' (Subtype.val ⁻¹' t) = t :=
    image_preimage_eq_of_subset (by simpa using hts)
  have hi := zInducing_subtype_val.zIrreducible_image.mp (e.symm ▸ ht)
  exact (subset_of_eq e.symm).trans (image_mono (hu.2 hi (image_subset_iff.mp h)))

theorem ZIsComponent.preimage_val (ht : ZIsComponent t s) :
    Subtype.val ⁻¹' t ∈ irreducibleComponents s := by
  have e : (Subtype.val : s → X) '' (Subtype.val ⁻¹' t) = t :=
    image_preimage_eq_of_subset (by simpa using ht.subset)
  refine ⟨zInducing_subtype_val.zIrreducible_image.mp (by rw [e]; exact ht.irreducible), ?_⟩
  intro u hu h
  exact image_subset_iff.mp (ht.maximal (ZIrreducible.image hu regular_subtype_val)
    (image_subset_iff.mpr fun x _ => x.prop)
    ((subset_of_eq e.symm).trans (image_mono h)))

theorem ZIrreducible.exists_component (ht : ZIrreducible t) (h : t ⊆ s) :
    ∃ u, ZIsComponent u s ∧ t ⊆ u := by
  have e : (Subtype.val : s → X) '' (Subtype.val ⁻¹' t) = t :=
    image_preimage_eq_of_subset (by simpa using h)
  obtain ⟨u, hu, hu'⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    ((Subtype.val : s → X) ⁻¹' t)
    (zInducing_subtype_val.zIrreducible_image.mp (by rw [e]; exact ht))
  exact ⟨_, zIsComponent_image_val hu, (subset_of_eq e.symm).trans (image_mono hu')⟩

theorem sUnion_zComponents : ⋃₀ zComponents s = s := by
  refine Subset.antisymm (sUnion_subset fun _ hu => (mem_zComponents.mp hu).subset) ?_
  intro x hx
  obtain ⟨u, hu, hu'⟩ := zIrreducible_singleton.exists_component (singleton_subset_iff.mpr hx)
  exact ⟨u, hu, hu' (mem_singleton _)⟩

theorem zComponents_eq_image :
    zComponents s = (fun u => Subtype.val '' u) '' irreducibleComponents s := by
  ext t
  rw [mem_zComponents]
  refine ⟨fun ht => ⟨_, ht.preimage_val,
    image_preimage_eq_of_subset (by simpa using ht.subset)⟩, ?_⟩
  rintro ⟨u, hu, rfl⟩
  exact zIsComponent_image_val hu

theorem finite_zComponents [ZFiniteType X] : (zComponents s).Finite := by
  rw [zComponents_eq_image]
  exact NoetherianSpace.finite_irreducibleComponents.image _

theorem ZIsComponent.exists_open [ZFiniteType X] (ht : ZIsComponent t s) :
    ∃ u, ZOpen u ∧ (s ∩ u).Nonempty ∧ s ∩ u ⊆ t := by
  obtain ⟨v, hv, hv', hv''⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ ht.preimage_val
  obtain ⟨u, hu, rfl⟩ := zInducing_subtype_val.zOpen_iff.mp hv
  obtain ⟨x, hx⟩ := hv'
  exact ⟨u, hu, ⟨x.val, x.prop, hx⟩, fun y hy => @hv'' ⟨y, hy.1⟩ hy.2⟩

theorem ZClosed.finite_decomposition [ZFiniteType X] (hs : ZClosed s) :
    ∃ S : Set (Set X), S.Finite ∧
      (∀ t ∈ S, ZClosed t) ∧ (∀ t ∈ S, ZIrreducible t) ∧ s = ⋃₀ S :=
  NoetherianSpace.exists_finite_set_isClosed_irreducible hs

theorem ZIsComponent.image_twist [HasSigma X] [RationalFrame X]
    (ht : ZIsComponent t s) (σ : GalC) :
    ZIsComponent (twist σ '' t) (twist σ '' s) := by
  refine ⟨ht.irreducible.image_twist σ, image_mono ht.subset, ?_⟩
  intro u hu hus h x hx
  have h' : twist σ.symm '' u ⊆ t := by
    apply ht.maximal (hu.image_twist _)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨_, hz, rfl⟩ := hus hy
      rwa [twist_symm_twist]
    · exact fun _ hy => ⟨_, h (mem_image_of_mem _ hy), twist_symm_twist σ _⟩
  exact ⟨_, h' (mem_image_of_mem _ hx), twist_twist_symm σ _⟩

/-! ## Constructible sets -/

theorem ZConstructible.isConstructible (hs : ZConstructible s) : IsConstructible s := hs

@[simp] theorem zConstructible_univ : ZConstructible (univ : Set X) := IsConstructible.univ

@[simp] theorem zConstructible_empty : ZConstructible (∅ : Set X) := IsConstructible.empty

theorem ZConstructible.compl (hs : ZConstructible s) : ZConstructible sᶜ :=
  isConstructible_compl.mpr hs

theorem ZConstructible.union (hs : ZConstructible s) (ht : ZConstructible t) :
    ZConstructible (s ∪ t) :=
  hs.isConstructible.union ht

theorem ZConstructible.inter (hs : ZConstructible s) (ht : ZConstructible t) :
    ZConstructible (s ∩ t) :=
  hs.isConstructible.inter ht

theorem ZConstructible.sdiff (hs : ZConstructible s) (ht : ZConstructible t) :
    ZConstructible (s \ t) :=
  hs.isConstructible.sdiff ht

theorem zConstructible_iUnion {ι : Sort*} [Finite ι] {f : ι → Set X}
    (hf : ∀ i, ZConstructible (f i)) : ZConstructible (⋃ i, f i) :=
  IsConstructible.iUnion hf

theorem zConstructible_iInter {ι : Sort*} [Finite ι] {f : ι → Set X}
    (hf : ∀ i, ZConstructible (f i)) : ZConstructible (⋂ i, f i) :=
  IsConstructible.iInter hf

theorem ZConstructible.induction {P : Set X → Prop} (hs : ZConstructible s)
    (op : ∀ s, ZOpen s → P s)
    (union : ∀ s t, P s → P t → P (s ∪ t))
    (compl : ∀ s, P s → P sᶜ) :
    P s :=
  IsConstructible.empty_union_induction (p := fun s _ => P s)
    (fun s h _ => op s h) (fun s _ t _ => union s t) (fun s _ => compl s) hs

theorem ZConstructible.dense_compl_frontier (hs : ZConstructible s) :
    Dense (frontier s)ᶜ := by
  refine hs.induction (P := fun s => Dense (frontier s)ᶜ) ?_ ?_ ?_
  · intro u hu
    rw [hu.isOpen.frontier_eq]
    intro x
    by_cases hx : x ∈ closure u
    · refine closure_mono ?_ hx
      exact fun _ hy h => h.2 hy
    · exact subset_closure (fun h => hx h.1)
  · intro u v hu hv
    refine (hu.inter_of_isOpen_left hv isClosed_frontier.isOpen_compl).mono ?_
    exact fun _ hx h => (frontier_union_subset u v h).elim (fun h => hx.1 h.1) (fun h => hx.2 h.2)
  · intro u hu
    rwa [frontier_compl]

/-- A dense constructible set contains a dense open. -/
theorem ZConstructible.exists_dense_open (hs : ZConstructible s) (hd : zClosure s = univ) :
    ∃ t, ZOpen t ∧ zClosure t = univ ∧ t ⊆ s := by
  refine ⟨_, isOpen_interior, ?_, interior_subset⟩
  rw [← closure_sdiff_frontier, show closure s = univ from hd, sdiff_eq, univ_inter]
  exact hs.dense_compl_frontier.closure_eq

variable [ZFiniteType X]

theorem ZOpen.zConstructible (hs : ZOpen s) : ZConstructible s :=
  IsRetrocompact.isConstructible hs (fun _ _ _ => isCompact_zariski _)

theorem ZClosed.zConstructible (hs : ZClosed s) : ZConstructible s :=
  isConstructible_compl.mp hs.compl.zConstructible

theorem ZConstructible.preimage {u : Set Y} (hu : ZConstructible u)
    {f : X → Y} (hf : Regular f) : ZConstructible (f ⁻¹' u) :=
  IsConstructible.preimage hf.continuous (fun _ _ _ _ _ _ => isCompact_zariski _) hu

/-- Constructible sets of an induced space are the pullbacks. -/
theorem ZInducing.zConstructible_iff [ZFiniteType Y] {f : X → Y} (hf : ZInducing f) :
    ZConstructible s ↔ ∃ t, ZConstructible t ∧ f ⁻¹' t = s := by
  constructor
  · intro hs
    refine hs.induction (P := fun s => ∃ t, ZConstructible t ∧ f ⁻¹' t = s) ?_ ?_ ?_
    · intro u hu
      obtain ⟨_, h, rfl⟩ := hf.zOpen_iff.mp hu
      exact ⟨_, h.zConstructible, rfl⟩
    · rintro _ _ ⟨_, hu, rfl⟩ ⟨_, hv, rfl⟩
      exact ⟨_, hu.union hv, rfl⟩
    · rintro _ ⟨_, hu, rfl⟩
      exact ⟨_, hu.compl, rfl⟩
  · rintro ⟨_, ht, rfl⟩
    exact ht.preimage hf.regular

theorem ZInducing.zConstructible_image [ZFiniteType Y] {f : X → Y} (hf : ZInducing f)
    (hr : ZConstructible (range f)) (hs : ZConstructible s) : ZConstructible (f '' s) := by
  obtain ⟨_, ht, rfl⟩ := hf.zConstructible_iff.mp hs
  rw [image_preimage_eq_inter_range]
  exact ht.inter hr

theorem ZConstructible.image_val (hs : ZConstructible s)
    {t : Set s} (ht : ZConstructible t) :
    ZConstructible (Subtype.val '' t) :=
  zInducing_subtype_val.zConstructible_image (by simpa using hs) ht

/-- If `s` is constructible and dense in `t`, it contains a relatively open
dense subset of `t`. No irreducibility assumptions. -/
theorem ZConstructible.exists_relative_dense_open (hs : ZConstructible s)
    (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ∃ u, ZOpen u ∧ t ∩ u ⊆ s ∧ t ⊆ zClosure (t ∩ u) := by
  have hd' : zClosure ((Subtype.val : t → X) ⁻¹' s) = univ := by
    rw [zClosure_subtype_preimage h]
    exact eq_univ_of_forall fun x => hd x.prop
  obtain ⟨_, ho, hd, h⟩ := (hs.preimage regular_subtype_val).exists_dense_open hd'
  obtain ⟨u, hu, rfl⟩ := zInducing_subtype_val.zOpen_iff.mp ho
  refine ⟨u, hu, fun x hx => @h ⟨x, hx.1⟩ hx.2, ?_⟩
  simpa [image_preimage_eq_inter_range, inter_comm u] using zClosure_eq_univ_subtype_iff.mp hd

/-- Constructible sets are finite unions of pieces, each a closed set
intersected with a principal open. -/
theorem ZConstructible.induction_piece {P : Set X → Prop} (hs : ZConstructible s)
    (piece : ∀ s, ZClosed s → ∀ f : coords X, P (s ∩ {x | f.val x ≠ 0}))
    (union : ∀ s t, P s → P t → P (s ∪ t)) : P s := by
  have : QuasiSeparatedSpace X := ⟨fun _ _ _ _ _ _ => isCompact_zariski _⟩
  let b (f : coords X) := {x | f.val x ≠ 0}
  refine IsConstructible.induction_of_isTopologicalBasis (P := fun s _ => P s)
    b isTopologicalBasis_zariski (fun _ => isCompact_zariski _) ?_
    (fun s _ t _ => union s t) s hs
  intro i t _
  rw [sdiff_eq, inter_comm]
  exact piece _ (zOpen_iUnion fun j => zOpen_iUnion fun _ => zOpen_coord_ne_zero j).compl i

end OAI.NumberTheory.Transcendence.Groups
