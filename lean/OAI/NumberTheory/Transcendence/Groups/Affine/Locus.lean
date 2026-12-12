module

public import OAI.NumberTheory.Transcendence.Groups.Tangent.Field
public import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
public import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension
public import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Dimension and locus over subfields

A point is generic in an affine set defined over K when its closure over K
is the set. Equivalently evaluation on the rational coordinate algebra is
injective. We prove uniqueness of generic points up to automorphism, and
compute the transcendence degree of the coordinates of a point as dimension
of its locus.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set
open Cardinal hiding univ

variable {K : Type} [Field K]

section

/-- OAI.NumberTheory.Transcendence degree is unchanged on passing to fractions. -/
theorem trdeg_fractions (K A L : Type) [Field K] [CommRing A] [IsDomain A] [Field L]
    [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L] :
    Algebra.trdeg K L = Algebra.trdeg K A := by
  have : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (nonZeroDivisors A)
  exact (trdeg_add_eq K A).symm.trans (by rw [trdeg_eq_zero (R := A), add_zero])

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_adjoin_field {L : Type} [Field L] [Algebra K L] (s : Set L) :
    Algebra.trdeg K (IntermediateField.adjoin K s) =
      Algebra.trdeg K (Algebra.adjoin K s) :=
  trdeg_fractions ..

variable [Algebra K ℂ]
variable {A : Type} [CommRing A] [Algebra K A]

theorem exists_injective_algHom [IsDomain A] (h : Algebra.trdeg K A ≤ Algebra.trdeg K ℂ) :
    ∃ f : A →ₐ[K] ℂ, Function.Injective f := by
  rw [← trdeg_fractions K A (FractionRing A)] at h
  obtain ⟨f⟩ := Fields.algHom_trdeg (lift_le.mpr h)
  exact ⟨f.comp (IsScalarTower.toAlgHom K A (FractionRing A)),
    f.injective.comp (IsFractionRing.injective ..)⟩

private theorem conjugate_field {L : Type} [Field L] [Algebra K L]
    (f g : L →ₐ[K] ℂ) (h : Algebra.trdeg K L < ℵ₀) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, ∀ a, σ (f a) = g a := by
  obtain ⟨σ,hσ⟩ := Fields.exists_extend (g.comp f.equivFieldRange.symm.toAlgHom)
    (.inl (f.equivFieldRange.trdeg_eq.symm.trans_lt h))
  refine ⟨σ, fun a => (hσ (f.equivFieldRange a)).trans ?_⟩
  exact congrArg g (f.equivFieldRange.symm_apply_apply a)

/-- Any two embeddings of a finite type K-algebra into ℂ are conjugate. -/
theorem conjugate_embeddings [Algebra.FiniteType K A] {f g : A →ₐ[K] ℂ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, ∀ a, σ (f a) = g a := by
  have : IsDomain A := Function.Injective.isDomain f hf
  obtain ⟨σ,hσ⟩ := conjugate_field (L := FractionRing A)
    (IsFractionRing.liftAlgHom hf) (IsFractionRing.liftAlgHom hg)
    ((trdeg_fractions K A _).trans_lt trdeg_lt_aleph0_of_finiteType)
  refine ⟨σ, fun a => ?_⟩
  have h := hσ (algebraMap A (FractionRing A) a)
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap,
      IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap] at h
  exact h

end

variable [Algebra K ℂ]
variable {X : Type} [Preaffine X] [HasSigma X] {s : Set X} {ι : Type}

/-! ## OAI.NumberTheory.Transcendence degree of rational coordinates -/

/-- Independence in the rational coordinate algebra via dominance. -/
theorem DefinedOver.algebraicIndependent_rcoords_iff (hs : DefinedOver K s)
    {f : ι → rcoords K s} :
    AlgebraicIndependent K f ↔
      Groups.zClosure (Set.range fun x i => (f i).val x) = univ := by
  have hac (p : MvPolynomial ι K) :
      MvPolynomial.aeval f p = 0 ↔
        ∀ y ∈ Set.range (fun x i => (f i).val x), MvPolynomial.aeval y p = 0 := by
    rw [Subtype.ext_iff, funext_iff, forall_mem_range]
    simp only [rcoord_mv_aeval_apply]
    rfl
  have hd := hs.range (rationalOn_pi_iff.mpr fun i => rationalOn_rcoord (f i))
  rw [← hd.zClosureOver_eq, algebraicIndependent_iff]
  simp only [hac]
  constructor
  · intro h
    refine eq_univ_of_forall fun x =>
      (zInducing_id.mem_zClosureOver_iff_polynomial equivariantOver_id).mpr fun p hp => ?_
    rw [h p hp, map_zero]
  · intro h p hp
    apply MvPolynomial.map_injective _ (algebraMap K ℂ).injective
    rw [map_zero]
    apply MvPolynomial.funext
    intro x
    rw [map_zero, MvPolynomial.eval_map]
    exact (zInducing_id.mem_zClosureOver_iff_polynomial equivariantOver_id).mp
      (h.ge (mem_univ x)) p hp

variable [RationalFrame X]

theorem DefinedOver.trdeg_rcoords [ZFiniteType X] (hs : DefinedOver K s) :
    Algebra.trdeg K (rcoords K s) = ↑(zdim s) := by
  apply le_antisymm
  · rw [cast_zdim, Algebra.trdeg]
    refine ciSup_le' ?_
    rintro ⟨t,ht⟩
    have hai : AlgebraicIndependent ℂ (fun i : t => rcoordsMap K s i.val) :=
      algebraicIndependent_coords_iff.mpr (hs.algebraicIndependent_rcoords_iff.mp ht)
    exact hai.cardinalMk_le_trdeg
  · rcases s.eq_empty_or_nonempty with rfl | hn
    · simp
    have := hn.to_subtype
    obtain ⟨e,he⟩ :=
      ((zInducing_rcoords (K := K)).exists_projection_iff (s := (univ : Set s))).mpr
        ⟨univ_nonempty, zdim_univ_subtype.ge⟩
    rw [image_univ] at he
    have hai : AlgebraicIndependent K e := hs.algebraicIndependent_rcoords_iff.mpr he
    exact (mk_fin _).ge.trans hai.cardinalMk_le_trdeg

/-! ## Generic points -/

theorem ZClosed.injective_rpoint_iff (hs : ZClosed s) (hd : DefinedOver K s) {x : s} :
    Function.Injective (rpoint K x) ↔ zClosureOver K {x.val} = s :=
  hd.injective_rpoint_iff.trans <| ⟨fun h =>
    (zClosureOver_minimal (singleton_subset_iff.mpr x.prop) hs hd).antisymm h,
    fun h => h.ge⟩

theorem injective_rpoint_locus (K : Type) [Field K] [Algebra K ℂ] (x : X) :
    Function.Injective (rpoint K (⟨x,subset_zClosureOver rfl⟩ : zClosureOver K {x})) :=
  definedOver_zClosureOver.injective_rpoint_iff.mpr (Subset.refl _)

theorem isDomain_rcoords_locus (K : Type) [Field K] [Algebra K ℂ] (x : X) :
    IsDomain (rcoords K (zClosureOver K {x})) :=
  Function.Injective.isDomain _ (injective_rpoint_locus K x)

omit [RationalFrame X] in
theorem ZIrreducible.isDomain_rcoords (hs : ZIrreducible s)
    (K : Type) [Field K] [Algebra K ℂ] :
    IsDomain (rcoords K s) := by
  have := hs.isDomain
  exact Function.Injective.isDomain _ rcoordsMap_injective

omit [RationalFrame X] in
theorem ZInducing.range_rpoint {g : s → ι → ℂ} (hg : ZInducing g)
    (hr : RationalOn K g) (hs : DefinedOver K s) (x : s) :
    (rpoint K x).range = Algebra.adjoin K (range (g x)) := by
  let f (i : ι) := (hg.regular.apply i).rcoord (rationalOn_pi_iff.mp hr i)
  rw [← Algebra.map_top, ← hg.adjoin_eq_top_rcoords (f := f) hs,
    AlgHom.map_adjoin, ← range_comp]
  rfl

variable [ZFiniteType X]

theorem DefinedOver.trdeg_range_rpoint (hs : DefinedOver K s) {x : s}
    (h : Function.Injective (rpoint K x)) :
    Algebra.trdeg K (rpoint K x).range = ↑(zdim s) :=
  (AlgEquiv.ofInjective _ h).trdeg_eq.symm.trans hs.trdeg_rcoords

theorem DefinedOver.injective_rpoint_of_trdeg (hs : DefinedOver K s)
    [IsDomain (rcoords K s)] {x : s}
    (h : ↑(zdim s) ≤ Algebra.trdeg K (rpoint K x).range) :
    Function.Injective (rpoint K x) := by
  have := hs.finiteType_rcoords
  exact Subtype.val_injective.comp
    (injective_of_surjective_trdeg _ (rpoint K x).rangeRestrict_surjective
      (hs.trdeg_rcoords.le.trans h))

theorem ZInducing.trdeg_of_injective_rpoint {g : s → ι → ℂ} (hg : ZInducing g)
    (hr : RationalOn K g) (hs : DefinedOver K s)
    {x : s} (hx : Function.Injective (rpoint K x)) :
    Algebra.trdeg K (IntermediateField.adjoin K (range (g x))) = ↑(zdim s) := by
  rw [trdeg_adjoin_field, ← hg.range_rpoint hr hs]
  exact hs.trdeg_range_rpoint hx

/-- Dimension of the closure of a point over K is transcendence degree
of its coordinates. -/
theorem ZInducing.trdeg_zClosureOver_singleton {g : X → ι → ℂ} (hg : ZInducing g)
    (hr : EquivariantOver K g) (x : X) :
    Algebra.trdeg K (IntermediateField.adjoin K (range (g x))) =
      ↑(zdim (zClosureOver K {x})) :=
  (hg.restrict (zClosureOver K {x})).trdeg_of_injective_rpoint (hr.restrict _) definedOver_zClosureOver
    (x := ⟨x,subset_zClosureOver rfl⟩) (injective_rpoint_locus K x)

theorem DefinedOver.trdeg_range_rpoint_locus (hs : DefinedOver K s) (x : s) :
    Algebra.trdeg K (rpoint K x).range = ↑(zdim (zClosureOver K {x.val})) := by
  obtain ⟨ι,g,hg,hr⟩ := exists_zInducing_rat X
  rw [← hg.trdeg_zClosureOver_singleton (hr.of_rat K), trdeg_adjoin_field,
    (hg.restrict s).range_rpoint ((hr.of_rat K).restrict s) hs]
  rfl

theorem ZClosed.generic_of_zdim_le (hs : ZClosed s) (hd : DefinedOver K s)
    [IsDomain (rcoords K s)] {x : X} (hx : x ∈ s)
    (h : zdim s ≤ zdim (zClosureOver K {x})) :
    zClosureOver K {x} = s :=
  (hs.injective_rpoint_iff hd (x := ⟨x,hx⟩)).mp (hd.injective_rpoint_of_trdeg
    ((Nat.cast_le.mpr h).trans_eq (hd.trdeg_range_rpoint_locus ⟨x,hx⟩).symm))

theorem zClosureOver_singleton_eq_of_zdim_le {x y : X}
    (h : y ∈ zClosureOver K {x})
    (hd : zdim (zClosureOver K {x}) ≤ zdim (zClosureOver K {y})) :
    zClosureOver K {y} = zClosureOver K {x} := by
  have := isDomain_rcoords_locus K x
  exact zClosed_zClosureOver.generic_of_zdim_le definedOver_zClosureOver h hd

theorem DefinedOver.exists_injective_rpoint_iff (hs : DefinedOver K s) [Affine s] :
    (∃ x : s, Function.Injective (rpoint K x)) ↔
      IsDomain (rcoords K s) ∧ ↑(zdim s) ≤ Algebra.trdeg K ℂ := by
  rw [← hs.trdeg_rcoords]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨Function.Injective.isDomain _ hx, trdeg_le_of_injective _ hx⟩
  · rintro ⟨hd,h⟩
    obtain ⟨f,hf⟩ := exists_injective_algHom h
    obtain ⟨x,rfl⟩ := hs.bijective_rpoint.2 f
    exact ⟨x,hf⟩

theorem DefinedOver.rpoint_conjugate (hs : DefinedOver K s) [ZSeparated s]
    {x y : s} (hx : Function.Injective (rpoint K x)) (hy : Function.Injective (rpoint K y)) :
    ∃ σ : GalC, Fixes σ K ∧ twist σ x.val = y.val := by
  have := hs.finiteType_rcoords
  obtain ⟨σ,hσ⟩ := conjugate_embeddings hx hy
  let z : s := ⟨_, hs _ (fixes_algEquiv σ) x.prop⟩
  have hz : z = y := rpoint_injective (K := K) <| AlgHom.ext fun f =>
    ((rationalOn_rcoord f).twist_eq (fixes_algEquiv σ) (x := x) (x' := z) rfl).symm.trans (hσ f)
  exact ⟨_,fixes_algEquiv σ, congrArg Subtype.val hz⟩

theorem zClosureOver_singleton_eq_iff [ZSeparated X] {x y : X} :
    zClosureOver K {x} = zClosureOver K {y} ↔
      ∃ σ : GalC, Fixes σ K ∧ twist σ x = y := by
  constructor
  · intro h
    have hy : y ∈ zClosureOver K {x} := h.ge (subset_zClosureOver rfl)
    exact definedOver_zClosureOver.rpoint_conjugate (injective_rpoint_locus K x)
      (y := ⟨y,hy⟩) (definedOver_zClosureOver.injective_rpoint_iff.mpr h.le)
  · rintro ⟨σ,hσ,rfl⟩
    exact (zClosureOver_singleton_eq_of_twist hσ).symm

end OAI.NumberTheory.Transcendence.Groups
