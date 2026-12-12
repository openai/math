module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.FG
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

/-! # Smoothly generated ideals -/

@[expose] public section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace RingHom

open MvPolynomial

variable {R A ι : Type*} [CommRing R] [CommRing A]
  {f : R →+* A} {z : ι → A}

lemma FormalCoord.smooth_eval₂ [_root_.Finite ι] (h : f.FormalCoord z)
    (hf : f.FinitePresentation) : (eval₂Hom f z).Smooth := by
  have hp : (eval₂Hom f z).FinitePresentation :=
    .of_comp_finiteType C (by rwa [eval₂Hom_comp_C])
      (finiteType_algebraMap.mpr inferInstance)
  let := (eval₂Hom f z).toAlgebra
  exact ⟨h,hp⟩

lemma FormalCoord.mem_nonZeroDivisors (h : f.FormalCoord z)
    (hf : f.FinitePresentation) (i : ι) : z i ∈ A⁰ := by
  let t := z ∘ fun _ : Unit ↦ i
  have ht : f.FormalCoord t := h.restrict (Function.injective_of_subsingleton _)
  have hx : X () ∈ (MvPolynomial Unit R)⁰ := isRegular_X.mem_nonZeroDivisors
  have := AlgebraicGeometry.Scheme.IdealSheafData.nonZeroDivisors_flat _
    (ht.smooth_eval₂ hf).flat hx
  simpa [t] using this

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S : Scheme.{u}} {f : X ⟶ S} {x : X}

open IdealSheafData

lemma Coord.mem_nonZeroDivisors {ι : Type*} {z : ι → X.Os x}
    (h : f.Coord x z) (i : ι) : z i ∈ (X.Os x)⁰ := by
  obtain ⟨U,hU,hx,-⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨V,hv,e,t,-,hV,ht,hp,hc⟩ :=
    (h.restrict (Function.injective_of_subsingleton (fun _ : Unit ↦ i))).exists_affine
      hU hx (show x ∈ (⊤ : X.Opens) from trivial)
  rw [← show _ = z i from ht ()]
  exact nonZeroDivisors_flat _ (flat_germOs hV x hv)
    (hc.mem_nonZeroDivisors hp ())

/-- The ideal is locally cut out by relative coordinates.
Ambient smoothness required only on the support. -/
structure SmoothIdeal (f : X ⟶ S) (I : X.IdealSheafData) : Prop where
  fg : I.FG
  coord : ∀ x ∈ I.support, ∃ (ι : Type u) (_ : Finite ι) (z : ι → X.Os x),
    f.Coord x z ∧ I.stalk x = Ideal.span (Set.range z)

variable {I : X.IdealSheafData}

lemma SmoothIdeal.smoothAt (h : f.SmoothIdeal I) (hx : x ∈ I.support) :
    f.SmoothAt x := by
  obtain ⟨_,_,_,hc,-⟩ := h.coord x hx
  exact hc.smoothAt

variable {Y T : Scheme.{u}}

lemma SmoothIdeal.precomp (h : f.SmoothIdeal I) (g : Y ⟶ X) [Smooth g] :
    (g ≫ f).SmoothIdeal (I.comap g) where
  fg := h.fg.comap g
  coord y hy := by
    rw [support_comap] at hy
    obtain ⟨ι,_,z,hc,e⟩ := h.coord (g y) hy
    exact ⟨ι,‹_›,_,hc.precomp (g.smoothAt y),by
      rw [stalk_comap, e, Ideal.map_span, ← Set.range_comp]⟩

lemma SmoothIdeal.postcomp (h : f.SmoothIdeal I) (g : S ⟶ T) [Smooth g] :
    (f ≫ g).SmoothIdeal I where
  fg := h.fg
  coord x hx := by
    obtain ⟨ι,_,z,hc,e⟩ := h.coord x hx
    exact ⟨ι,‹_›,z,hc.postcomp (g.smoothAt _),e⟩

lemma SmoothIdeal.baseChange (h : f.SmoothIdeal I) {g : Y ⟶ T}
    {i : Y ⟶ X} {j : T ⟶ S} (sq : IsPullback i g f j) :
    g.SmoothIdeal (I.comap i) where
  fg := h.fg.comap i
  coord y hy := by
    rw [support_comap] at hy
    obtain ⟨ι,_,z,hc,e⟩ := h.coord (i y) hy
    exact ⟨ι,‹_›,_,hc.baseChange sq,by
      rw [stalk_comap, e, Ideal.map_span, ← Set.range_comp]⟩

lemma Coord.smoothIdeal_coord {ι : Type*} [Finite ι] {z : ι → X.Os x}
    (h : f.Coord x z) (e : I.stalk x = Ideal.span (Set.range z)) :
    ∃ (ι : Type u) (_ : Finite ι) (z : ι → X.Os x),
      f.Coord x z ∧ I.stalk x = Ideal.span (Set.range z) := by
  let b := (equivShrink.{u} ι).symm
  exact ⟨_,Finite.of_injective _ b.injective,z ∘ b,h.reindex b,by
    rw [Set.range_comp, b.surjective.range_eq, Set.image_univ, e]⟩

end AlgebraicGeometry.Scheme.Hom
