module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Infinitesimal lifting in an affine open

We need only lifting problems in which the given lift on the closed subscheme
lands in a single affine open. Existence for a smooth structure map can then
be read directly from ring smoothness. Conversely, unique solvability of
such lifting problems implies étaleness (assuming local finite presentation).
-/

@[expose] public section

noncomputable section

namespace SAV.Infinitesimal

open CategoryTheory AlgebraicGeometry
open Function (Surjective Injective)

universe u

variable {X Y : Scheme.{u}} {R S : CommRingCat.{u}}

variable {U : X.Opens}

/-- The point corresponding to a ring map out of an affine chart. -/
def affine (hU : IsAffineOpen U) (p : Γ(X, U) ⟶ R) : Spec R ⟶ X :=
  Spec.map p ≫ hU.fromSpec

lemma affine_injective (hU : IsAffineOpen U) :
    Injective (affine (R := R) hU) := by
  intro p q h
  exact Spec.map_inj.mp ((cancel_mono hU.fromSpec).mp h)

lemma affine_mem (hU : IsAffineOpen U) (p : Γ(X, U) ⟶ R) (x : Spec R) :
    affine hU p x ∈ U :=
  show affine hU p x ∈ (U : Set X) from
    hU.range_fromSpec ▸ Set.mem_range_self (Spec.map p x)

lemma affine_exists (hU : IsAffineOpen U)
    (P : Spec R ⟶ X) (hP : ∀ x, P x ∈ U) :
    ∃ p : Γ(X, U) ⟶ R, affine hU p = P := by
  have h : Set.range P ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨x, rfl⟩
    exact hP x
  obtain ⟨p, hp⟩ := Spec.map_surjective (IsOpenImmersion.lift _ _ h)
  exact ⟨p, by rw [affine, hp, IsOpenImmersion.lift_fac]⟩

lemma pre_affine (hU : IsAffineOpen U)
    (p : Γ(X, U) ⟶ R) (φ : R ⟶ S) :
    Spec.map φ ≫ affine hU p = affine hU (p ≫ φ) :=
  (Spec.map_comp_assoc _ _ _).symm

lemma post_affine (hU : IsAffineOpen U)
    (p : Γ(X, U) ⟶ R) (f : X ⟶ Y) {V : Y.Opens}
    (hV : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V) :
    affine hU p ≫ f = affine hV (f.appLE V U e ≫ p) := by
  rw [affine, Category.assoc, ← hV.SpecMap_appLE_fromSpec f hU e,
    affine, Spec.map_comp_assoc]

lemma spec_surjective (φ : R ⟶ S) (hs : Function.Surjective φ.hom)
    (h₂ : RingHom.ker φ.hom ^ 2 = ⊥) :
    Function.Surjective (Spec.map φ) := by
  change Function.Surjective (PrimeSpectrum.comap φ.hom)
  intro x
  change x ∈ Set.range (PrimeSpectrum.comap φ.hom)
  rw [range_comap_of_surjective _ _ hs]
  have : RingHom.ker φ.hom * RingHom.ker φ.hom ≤ x.asIdeal := by
    rw [← sq, h₂]; exact bot_le
  exact or_self_iff.mp (x.isPrime.mul_le.mp this)

/-- The quotient morphism as an arrow of commutative rings. -/
abbrev quotient (R : CommRingCat.{u}) (I : Ideal R) : R ⟶ .of (R ⧸ I) :=
  CommRingCat.ofHom (Ideal.Quotient.mk I)

lemma spec_surjective_quotient (I : Ideal R) (h₂ : I ^ 2 = ⊥) :
    Function.Surjective (Spec.map (quotient R I)) :=
  spec_surjective _ Ideal.Quotient.mk_surjective <| by
    change RingHom.ker (Ideal.Quotient.mk I) ^ 2 = ⊥
    rw [Ideal.mk_ker, h₂]

section RingLifting

variable {A B : CommRingCat.{u}} (f : A ⟶ B)

-- Smoothness, specialized to lifting into the test affine scheme.
private lemma ring_smooth (hf : f.hom.Smooth)
    (I : Ideal R) (h₂ : I ^ 2 = ⊥)
    (P : B ⟶ .of (R ⧸ I)) (Q : A ⟶ R)
    (h : f ≫ P = Q ≫ quotient R I) :
    ∃ L : B ⟶ R, f ≫ L = Q ∧ L ≫ quotient R I = P := by
  letI := f.hom.toAlgebra
  letI := Q.hom.toAlgebra
  have : Algebra.Smooth A B := hf
  let p : B →ₐ[A] R ⧸ I :=
    { P.hom with commutes' := fun x => congr($(h).hom x) }
  obtain ⟨l, hl⟩ := Algebra.FormallySmooth.exists_lift I ⟨2, h₂⟩ p
  refine ⟨CommRingCat.ofHom l.toRingHom, ?_, ?_⟩
  · ext x; exact l.commutes x
  · ext x; exact congr($(hl) x)

private lemma ring_etale (hf : f.hom.FinitePresentation)
    (H : ∀ (R : CommRingCat.{u}) (I : Ideal R), I ^ 2 = ⊥ →
      ∀ (P : B ⟶ .of (R ⧸ I)) (Q : A ⟶ R),
      f ≫ P = Q ≫ quotient R I →
      ∃! L : B ⟶ R, f ≫ L = Q ∧ L ≫ quotient R I = P) :
    f.hom.Etale := by
  letI := f.hom.toAlgebra
  refine Algebra.Etale.mk (Algebra.FormallyEtale.iff_comp_bijective.mpr ?_) hf
  intro R _ _ I h₂

  rw [Function.bijective_iff_existsUnique]
  intro p
  obtain ⟨L, ⟨hL, hq⟩, uniq⟩ := H (.of R) I h₂ (CommRingCat.ofHom p.toRingHom)
    (CommRingCat.ofHom (algebraMap A R)) (by ext x; exact p.commutes x)
  refine ⟨{ L.hom with commutes' := fun x => congr($(hL).hom x) }, ?_, fun l hl => ?_⟩
  · ext x; exact congr($(hq).hom x)
  · have e := uniq (CommRingCat.ofHom l.toRingHom)
      ⟨by ext x; exact l.commutes x, by ext x; exact congr($(hl) x)⟩
    ext x; exact congr($(e).hom x)

end RingLifting

section Lifting

lemma smooth_lift (f : X ⟶ Y) [Smooth f] [IsAffine Y]
    (I : Ideal R) (h₂ : I ^ 2 = ⊥)
    (P : Spec (.of (R ⧸ I)) ⟶ X) (Q : Spec R ⟶ Y)
    (comm : P ≫ f = Spec.map (quotient R I) ≫ Q)
    (hU : IsAffineOpen U) (hP : ∀ x, P x ∈ U) :
    ∃ L : Spec R ⟶ X, L ≫ f = Q ∧ Spec.map (quotient R I) ≫ L = P := by
  have hV := isAffineOpen_top Y
  have e : U ≤ f ⁻¹ᵁ ⊤ := le_top
  obtain ⟨p, rfl⟩ := affine_exists hU P hP
  obtain ⟨q, rfl⟩ := affine_exists hV Q (fun _ => trivial)
  rw [post_affine _ _ _ hV e, pre_affine] at comm
  obtain ⟨l, hl, hq⟩ :=
    ring_smooth _ (f.smooth_appLE hV hU e) I h₂ p q (affine_injective _ comm)
  exact ⟨affine hU l, by rw [post_affine _ _ _ hV e, hl], by rw [pre_affine, hq]⟩

/-- Infinitesimal criterion with tests contained in an affine open. -/
lemma etale_of_lift (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    (H : ∀ (R : CommRingCat.{u}) (I : Ideal R), I ^ 2 = ⊥ →
      ∀ (P : Spec (.of (R ⧸ I)) ⟶ X) (Q : Spec R ⟶ Y),
        P ≫ f = Spec.map (quotient R I) ≫ Q →
        ∀ U : X.Opens, IsAffineOpen U → (∀ x, P x ∈ U) →
        ∃! L : Spec R ⟶ X, L ≫ f = Q ∧ Spec.map (quotient R I) ≫ L = P) :
    Etale f := by
  constructor
  intro V hV U hU e
  apply ring_etale _ (f.finitePresentation_appLE hV hU e)
  intro R I h₂ p q h
  obtain ⟨L, ⟨hL, hq⟩, uniq⟩ :=
    H R I h₂ (affine hU p) (affine hV q)
      (by rw [post_affine _ _ _ hV e, h, pre_affine]) U hU (affine_mem hU p)
  have hLU (x) : L x ∈ U := by
    obtain ⟨x, rfl⟩ := spec_surjective_quotient I h₂ x
    change (Spec.map _ ≫ L) x ∈ U
    rw [hq]
    exact affine_mem ..
  obtain ⟨l, rfl⟩ := affine_exists hU L hLU
  rw [post_affine _ _ _ hV e] at hL
  rw [pre_affine] at hq
  refine ⟨l, ⟨affine_injective _ hL, affine_injective _ hq⟩, ?_⟩
  rintro m ⟨hm, hm'⟩
  exact affine_injective _ <| uniq (affine hU m)
    ⟨by rw [post_affine _ _ _ hV e, hm], by rw [pre_affine, hm']⟩

end Lifting

end SAV.Infinitesimal
