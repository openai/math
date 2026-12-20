module

public import OAI.NumberTheory.ShaAV.Pow.Etale
public import OAI.NumberTheory.ShaAV.Pow.API

set_option backward.isDefEq.respectTransparency false

/-!
# Torsion points and division

We deduce pointwise consequences of étaleness and surjectivity of multiplication.
For finiteness of field-valued solutions it suffices that sections of an étale
map are open immersions, and that the space in question is Noetherian.
-/

public section

namespace SAV.Pow

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/-- A section of an étale morphism is an open immersion. -/
lemma section_open {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] (s : Y ⟶ X)
    (hs : s ≫ f = 𝟙 _) : IsOpenImmersion s := by
  have : MorphismProperty.HasOfPostcompProperty
      (@IsOpenImmersion : MorphismProperty Scheme.{u}) (@Etale) := by
    rw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
    intro _ _ g hg
    rw [MorphismProperty.diagonal_iff]
    infer_instance
  exact MorphismProperty.of_postcomp @IsOpenImmersion (W' := @Etale) s f
    (by infer_instance) (by rw [hs]; infer_instance)

lemma factor_section {X Y S : Scheme.{u}} (f : X ⟶ Y) [Etale f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 _)
    (u : S ⟶ X) (hu : Set.range u ⊆ Set.range s) :
    u ≫ f ≫ s = u := by
  have := section_open f s hs
  have e := IsOpenImmersion.lift_fac _ _ hu
  calc
    _ = (IsOpenImmersion.lift _ _ hu ≫ s) ≫ f ≫ s := by rw [e]
    _ = _ := by rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp, e]

variable {F : Type u} [Field F] {X : Scheme.{u}}

lemma finite_sections (f : X ⟶ Spec (.of F)) [Etale f] [QuasiCompact f] :
    Finite {s : Spec (.of F) ⟶ X // s ≫ f = 𝟙 _} := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : AlgebraicGeometry.IsNoetherian X := {}
  let z : Spec (.of F) := IsLocalRing.closedPoint F
  let a : {s : Spec (.of F) ⟶ X // s ≫ f = 𝟙 _} → X := fun s => s.val z
  have inj : Function.Injective a := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ e
    apply Subtype.ext
    have hu : Set.range s ⊆ Set.range t := by
      rintro _ ⟨w, rfl⟩; rw [show w = z by exact Subsingleton.elim ..]; exact ⟨z, e.symm⟩
    have h := factor_section f t ht s hu
    rw [← Category.assoc, hs, Category.id_comp] at h
    exact h.symm
  have h : (Set.range a).Finite := by
    apply (TopologicalSpace.NoetherianSpace.isCompact _).finite
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    rintro _ ⟨s, rfl⟩
    have := section_open f s.val s.property
    refine ⟨Set.range s.val, s.val.isOpenMap.isOpen_range, ?_⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨w, rfl⟩, -⟩; rw [show w = z by exact Subsingleton.elim ..]; rfl

    · exact Set.singleton_subset_iff.mpr ⟨⟨z, rfl⟩, Set.mem_range_self s⟩
  have := h.to_subtype
  exact Finite.of_injective (Set.rangeFactorization a) (fun _ _ e => inj (congrArg Subtype.val e))

/-- Sections exhaust the space in the étale case over an algebraically closed field. -/
lemma sections_cover [IsAlgClosed F] (f : X ⟶ Spec (.of F)) [Etale f] (x : X) :
    ∃ s : Spec (.of F) ⟶ X, s ≫ f = 𝟙 _ ∧ x ∈ Set.range s := by
  have := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨y, hy, hyc⟩ :=
    nonempty_inter_closedPoints (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
  obtain ⟨⟨s, hs⟩, ha⟩ := (pointEquivClosedPoint f).surjective ⟨y, hyc⟩
  have := section_open f s hs
  refine ⟨s, hs, ?_⟩
  have h : y ∈ Set.range s := ⟨IsLocalRing.closedPoint F, congrArg Subtype.val ha⟩
  obtain ⟨_, hz, rfl⟩ := mem_closure_iff.mp hy (Set.range s) s.isOpenMap.isOpen_range h
  exact hz

variable {Y : Scheme.{u}}

/-- Finite fibres on field-valued points. -/
lemma finite_lifts (f : X ⟶ Y) [Etale f] [QuasiCompact f]
    (y : Spec (.of F) ⟶ Y) :
    Finite {x : Spec (.of F) ⟶ X // x ≫ f = y} := by
  have := finite_sections (pullback.snd f y)
  let g (x : {x : Spec (.of F) ⟶ X // x ≫ f = y}) :
      {s : Spec (.of F) ⟶ pullback f y // s ≫ pullback.snd f y = 𝟙 _} :=
    ⟨pullback.lift x.val (𝟙 _) (by rw [x.property, Category.id_comp]), pullback.lift_snd ..⟩
  refine Finite.of_injective g ?_
  intro x x' e
  have h := congr($(e).val ≫ pullback.fst f y)
  exact Subtype.ext (by simpa only [g, pullback.lift_fst] using h)

/-- Lift an algebraically closed field point. -/
lemma exists_lift [IsAlgClosed F] (f : X ⟶ Y) [Etale f] [Surjective f]
    (y : Spec (.of F) ⟶ Y) :
    ∃ x : Spec (.of F) ⟶ X, x ≫ f = y := by
  obtain ⟨z, -⟩ := (pullback.snd f y).surjective (IsLocalRing.closedPoint F)
  obtain ⟨s, hs, -⟩ := sections_cover (pullback.snd f y) z
  exact ⟨s ≫ pullback.fst f y,
    by rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]⟩

/-- A lift over a larger field descends to a lift over the algebraically closed field. -/
lemma descend_lift [IsAlgClosed F] (f : X ⟶ Y) [Etale f]
    (y : Spec (.of F) ⟶ Y)
    {L : Type u} [Field L] (j : Spec (.of L) ⟶ Spec (.of F))
    (x : Spec (.of L) ⟶ X) (h : x ≫ f = j ≫ y) :
    ∃ z : Spec (.of F) ⟶ X, z ≫ f = y ∧ j ≫ z = x := by
  let t := pullback.lift x j h
  obtain ⟨s, hs, ht⟩ :=
    sections_cover (pullback.snd f y) (t (IsLocalRing.closedPoint L))
  have hjs : j ≫ s = t := by
    rw [← pullback.lift_snd x j h, Category.assoc]
    apply factor_section _ _ hs
    rintro _ ⟨w, rfl⟩
    rw [show w = IsLocalRing.closedPoint L by exact Subsingleton.elim ..]
    exact ht
  refine ⟨s ≫ pullback.fst f y, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  · rw [← Category.assoc, hjs]
    exact pullback.lift_fst ..

open Infinitesimal

variable {k : Type} [Field k] (A : AbVar k)
variable {R : Type} [CommRing R] [Algebra k R]

private lemma realize {n : ℕ} (y : A.Point R) (x : Spec (.of R) ⟶ A.sch.left)
    (h : x ≫ (A.times n).left = underlying A y) :
    ∃ z : A.Point R, n • z = y ∧ underlying A z = x := by

  have hx : x ≫ A.sch.hom = (spec k R).hom := by
    rw [← (A.times n).w, ← Category.assoc, h]
    exact (Additive.toMul y).w
  refine ⟨Additive.ofMul (Over.homMk x hx), underlying_inj A ?_, rfl⟩
  rw [A.underlying_nsmul]
  exact h

instance : PowAPI where
  surj A F _ _ _ n hn y := by
    have := A.times_etale hn
    have := A.times_surj hn
    obtain ⟨x, hx⟩ := exists_lift (A.times n).left (underlying A y)
    obtain ⟨z, hz, -⟩ := realize A y x hx
    exact ⟨z, hz⟩
  finite A F _ _ n hn := by
    have := A.times_etale hn
    have := A.times_proper n
    have := finite_lifts (A.times n).left (underlying A (0 : A.Point F))
    refine Set.finite_coe_iff.mp (Finite.of_injective
      (β := {x : Spec (.of F) ⟶ A.sch.left // x ≫ (A.times n).left = underlying A 0})
      (fun x => ⟨underlying A x.val, ?_⟩) ?_)
    · rw [← A.underlying_nsmul]
      exact congrArg (underlying A) x.property
    · exact fun _ _ e => Subtype.ext (underlying_inj A (congrArg Subtype.val e))
  desc A n hn F L _ _ _ _ _ f x hx := by
    have := A.times_etale hn
    obtain ⟨z, hz, e⟩ := descend_lift (A.times n).left (underlying A (0 : A.Point F))
      (Join.ιφ f) (underlying A x)
      (by rw [← A.underlying_nsmul, hx, ← underlying_map, map_zero])
    obtain ⟨y, hy, rfl⟩ := realize A 0 z hz
    exact ⟨y, hy, underlying_inj A e⟩

end SAV.Pow
