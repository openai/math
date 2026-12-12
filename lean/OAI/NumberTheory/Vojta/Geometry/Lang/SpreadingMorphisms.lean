module

public import OAI.NumberTheory.Vojta.Geometry.Marking.GenericInclusions
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Spreading a morphism over a generic neighbourhood

Wrapper around
`Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`.
We form the inverse system of restrictions of X to affine
neighbourhoods of the generic point; any cone maps canonically to X
with range inside the generic fibre (`universal`), giving the limit.
Apply the lemma to descend a morphism.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry.Lang

variable {S : Scheme.{0}} [IsIntegral S] {U₀ : S.Opens}

private abbrev Idx (U₀ : S.Opens) :=
  { U : S.Opens // U ≤ U₀ ∧ genericPoint S ∈ U ∧ IsAffineOpen U }

private lemma exists_idx (h : genericPoint S ∈ U₀) (V : S.Opens)
    (hv : genericPoint S ∈ V) : ∃ i : Idx U₀, i.val ≤ V := by
  obtain ⟨W, aff, hx, sub⟩ :=
    exists_isAffineOpen_mem_and_subset (show genericPoint S ∈ U₀ ⊓ V from ⟨h, hv⟩)
  exact ⟨⟨W, fun _ hw => (sub hw).1, hx, aff⟩, fun _ hw => (sub hw).2⟩

private lemma cofiltered (h : genericPoint S ∈ U₀) : IsCofiltered (Idx U₀) where
  nonempty := (exists_idx h U₀ h).nonempty
  cone_objs i j := by
    obtain ⟨k, hh⟩ := exists_idx h (i.val ⊓ j.val) ⟨i.property.2.1, j.property.2.1⟩
    exact ⟨k, homOfLE (le_inf_iff.mp hh).1, homOfLE (le_inf_iff.mp hh).2, trivial⟩
  cone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim ..⟩

variable {X F : Scheme.{0}} (x : X ⟶ S)

private abbrev diag (U₀ : S.Opens) : Idx U₀ ⥤ Scheme.{0} where
  obj i := (x ⁻¹ᵁ i.val).toScheme
  map g := X.homOfLE (x.preimage_mono (leOfHom g))
  map_id i := by simp
  map_comp _ _ := by simp

private abbrev leg (i : Idx U₀) : (diag x U₀).obj i ⟶ X := (x ⁻¹ᵁ i.val).ι

private lemma diag_leg {i j : Idx U₀} (g : i ⟶ j) :
    (diag x U₀).map g ≫ leg x j = leg x i := X.homOfLE_ι (x.preimage_mono (leOfHom g))

private lemma affine {i j : Idx U₀} (g : i ⟶ j) :
    IsAffineHom ((diag x U₀).map g) := by
  let d : i.val.toScheme ⟶ j.val.toScheme := S.homOfLE (leOfHom g)
  have hd : d ≫ j.val.ι = i.val.ι := S.homOfLE_ι (leOfHom g)
  have hi : IsPullback (leg x i) (x ∣_ i.val) x i.val.ι :=
    (isPullback_morphismRestrict x i.val).flip
  have hj : IsPullback (leg x j) (x ∣_ j.val) x j.val.ι :=
    (isPullback_morphismRestrict x j.val).flip
  have sq : IsPullback ((diag x U₀).map g) (x ∣_ i.val) (x ∣_ j.val) d := by
    refine .of_right ?_ ?_ hj
    · rw [diag_leg, hd]
      exact hi
    · rw [← cancel_mono j.val.ι, Category.assoc, ← hj.w, Category.assoc _ d, hd, ← hi.w,
        ← Category.assoc, diag_leg]
  have : IsAffine i.val.toScheme := i.property.2.2
  have : IsAffine j.val.toScheme := j.property.2.2
  exact MorphismProperty.of_isPullback (P := @IsAffineHom) sq.flip inferInstance

variable {x} {K : Type} [Field K] {η : Sp K ⟶ S} {f : F ⟶ X} {p : F ⟶ Sp K}

private lemma leg_mono (i : Idx U₀) : Mono (leg x i) :=
  inferInstanceAs (Mono (x ⁻¹ᵁ i.val).ι)

set_option backward.isDefEq.respectTransparency false in
private lemma universal (hη : IsGenericInclusion η) (sq : IsPullback f p x η)
    (h : genericPoint S ∈ U₀) (s : Cone (diag x U₀)) :
    ∃ l : s.pt ⟶ F, ∀ i, l ≫ f = s.π.app i ≫ leg x i := by
  have := cofiltered h
  obtain ⟨i, _⟩ := exists_idx h U₀ h
  let a : s.pt ⟶ X := s.π.app i ≫ leg x i
  have ha (j) : a = s.π.app j ≫ leg x j := by
    obtain ⟨k, g, g', _⟩ := IsCofilteredOrEmpty.cone_objs i j
    unfold a
    rw [← s.w g, Category.assoc, diag_leg,
      ← s.w g', Category.assoc, diag_leg]
  have := hη.flat
  have := hη.isPreimmersion
  have : QuasiCompact η := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  obtain ⟨b, e⟩ := exists_lift_flat_mono η (a ≫ x) (by
    rw [hη.range_eq]
    rintro _ ⟨z, rfl⟩
    change (a ≫ x) z = genericPoint S
    refine (Specializes.antisymm ?_ ((genericPoint_spec S).specializes trivial)).eq
    rw [specializes_iff_forall_open]
    intro V hv hx
    obtain ⟨j, le⟩ := exists_idx h ⟨V, hv⟩ hx
    rw [ha j, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact le (s.π.app j z).property)
  exact ⟨sq.lift a b e.symm, fun j => (sq.lift_fst ..).trans (ha j)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Spread a morphism on the generic fibre of X/S to a generic neighbourhood.
One can insist that it's a morphism over a given base T. -/
public lemma spreadHom [IsLocallyNoetherian S] [LocallyOfFiniteType x] [QuasiCompact x]
    (hη : IsGenericInclusion η) (sq : IsPullback f p x η)
    {Y T : Scheme.{0}} (y : Y ⟶ T) [LocallyOfFinitePresentation y] (z : X ⟶ T)
    (a : F ⟶ Y) (ha : a ≫ y = f ≫ z)
    (h : genericPoint S ∈ U₀) :
    ∃ (U : S.Opens) (_ : U ≤ U₀) (_ : genericPoint S ∈ U)
      (r : F ⟶ (x ⁻¹ᵁ U).toScheme) (b : (x ⁻¹ᵁ U).toScheme ⟶ Y),
      r ≫ (x ⁻¹ᵁ U).ι = f ∧ r ≫ b = a ∧ b ≫ y = (x ⁻¹ᵁ U).ι ≫ z := by
  have leg_mono' (i : Idx U₀) : Mono (leg x i) := leg_mono i
  have leg_lift (i : Idx U₀) : ∃ r, r ≫ leg x i = f := by
    have hi : Set.range f ⊆ Set.range (x ⁻¹ᵁ i.val).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨v, rfl⟩
      change x (f v) ∈ i.val
      rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply, hη.apply_eq]
      exact i.property.2.1
    exact ⟨_, IsOpenImmersion.lift_fac _ _ hi⟩
  choose r hr using leg_lift
  let c : Cone (diag x U₀) :=
    { pt := F
      π :=
        { app := r
          naturality := by
            intro i j g
            change 𝟙 F ≫ r j = r i ≫ (diag x U₀).map g
            rw [Category.id_comp, ← cancel_mono (leg x j), hr,
              Category.assoc, diag_leg, hr] } }
  have := hη.isPreimmersion
  have : Mono f := MorphismProperty.of_isPullback
    (P := MorphismProperty.monomorphisms _) sq.flip (inferInstanceAs (Mono η))
  let hc : IsLimit c := .ofExistsUnique (by
    intro s
    obtain ⟨l, hl⟩ := universal hη sq h s
    refine ⟨l, ?_, ?_⟩
    · intro i
      change l ≫ r i = _
      rw [← cancel_mono (leg x i), Category.assoc, hr, hl i]
    · intro m hm
      obtain ⟨i, _⟩ := exists_idx h U₀ h
      rw [← cancel_mono f, hl i, ← hr i, ← Category.assoc, hm i])
  let t : diag x U₀ ⟶ (Functor.const _).obj T :=
    { app := fun i => leg x i ≫ z
      naturality := by
        intro i j g
        change (diag x U₀).map g ≫ leg x j ≫ z = (leg x i ≫ z) ≫ 𝟙 T
        rw [Category.comp_id, ← Category.assoc, diag_leg] }
  have cone : c.π ≫ t = (Functor.const _).map (a ≫ y) := by
    ext i
    change r i ≫ leg x i ≫ z = a ≫ y
    rw [← Category.assoc, hr, ha]
  have := cofiltered h
  have aff {i j} (g : i ⟶ j) : IsAffineHom ((diag x U₀).map g) := affine x g
  have cp (i) : CompactSpace ((diag x U₀).obj i) := by
    have : IsAffine i.val.toScheme := i.property.2.2
    exact QuasiCompact.compactSpace_of_compactSpace (x ∣_ i.val)
  have sep (i) : QuasiSeparatedSpace ((diag x U₀).obj i) := by
    have := LocallyOfFiniteType.isLocallyNoetherian ((x ⁻¹ᵁ i.val).ι ≫ x)
    have : IsLocallyNoetherian ((diag x U₀).obj i) := this
    infer_instance
  obtain ⟨i, b, e, e'⟩ :=
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation _ t y c hc a cone
  exact ⟨i.val, i.property.1, i.property.2.1, r i, b, hr i, e, e'⟩

end OAI.NumberTheory.Vojta.Geometry.Lang
