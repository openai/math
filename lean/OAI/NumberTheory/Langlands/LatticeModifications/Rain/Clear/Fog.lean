module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rain.Prism
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Geometric coincidence
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rain

open AG AG.Space CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k}

namespace Clear

variable {f : X ⟶ Y}
variable (h : OpenImm (diagonal f))
include h

private lemma iff (x y : X A) (e : f.app x = f.app y) :
    (∀ p, point (X := pb f f) ⟨(x,y),e⟩ p ∈ Set.range (ptMap (diagonal f))) ↔ x = y := by
  constructor
  · intro g
    obtain ⟨z,he⟩ := h.exists_lift_point _ g
    obtain ⟨e1,e2⟩ := Prod.mk.inj (congrArg Subtype.val he)
    exact e1.symm.trans e2
  · rintro rfl p
    exact ⟨point x p, rfl⟩

lemma exists_open (x y : X A) (e : f.app x = f.app y) :
    ∃ U : Set (PrimeSpectrum A), IsOpen U ∧ ∀ (P : Prism k) (φ : A ⟶ P.R),
      primeMap φ P.star ∈ U ↔ X.map φ x = X.map φ y := by
  refine ⟨_, h.isOpen.preimage (continuous_point (X := pb f f) ⟨(x,y),e⟩), ?_⟩
  intro P φ
  erw [Set.mem_preimage, ←point_map]
  have he : f.app (X.map φ x) = f.app (X.map φ y) := by
    rw [f.naturality,f.naturality,e]
  rw [← iff h _ _ he]
  exact ⟨fun i p => by rw [P.star_eq p]; exact i, fun i => i P.star⟩

lemma reflects (x y : X A) (e : f.app x = f.app y)
    {B} (φ : A ⟶ B) (hu : Function.Surjective (primeMap φ)) (g : X.map φ x = X.map φ y) :
    x = y := by
  refine (iff h _ _ e).mp fun p => ?_
  obtain ⟨q,rfl⟩ := hu p
  have he : f.app (X.map φ x) = f.app (X.map φ y) := congrArg _ g
  erw [←point_map]
  exact (iff h _ _ he).mpr g q

lemma reflects_beam {P Q : Prism k} (φ : P.R ⟶ Q.R) {x y : X P.R}
    (e : f.app x = f.app y) (g : X.map φ x = X.map φ y) : x = y :=
  reflects h x y e φ (fun p => ⟨Q.star,(P.star_eq _).trans (P.star_eq p).symm⟩) g

lemma tuple {D : Type*} [TopologicalSpace D] [CompactSpace D] {x y : D → X A}
    (hx : IsLocallyConstant x) (hy : IsLocallyConstant y) (e : ∀ d, f.app (x d) = f.app (y d)) :
    ∃ U : Set (PrimeSpectrum A), IsOpen U ∧ ∀ (P : Prism k) (φ : A ⟶ P.R),
      primeMap φ P.star ∈ U ↔ ∀ d, X.map φ (x d) = X.map φ (y d) := by
  let E := Set.range fun d => (x d,y d)
  have : Finite E := (hx.prodMk hy).range_finite
  have he (i : E) : f.app i.val.1 = f.app i.val.2 := by
    obtain ⟨_,d,rfl⟩ := i; exact e d
  choose U ho heq using fun i => exists_open h _ _ (he i)
  refine ⟨_, isOpen_iInter_of_finite ho, fun P φ => ?_⟩
  simp_rw [Set.mem_iInter, heq]
  exact ⟨fun hj d => hj ⟨_,d,rfl⟩, fun hj i => by obtain ⟨_,d,rfl⟩ := i; exact hj d⟩

lemma ext {Z : Space k} {g i : Z ⟶ X} (e : ∀ {A} (z : Z A), f.app (g.app z) = f.app (i.app z))
    (eq : ∀ (P : Prism k) (z : Z P.R), g.app z = i.app z) : g = i := by
  ext A z
  rw [← iff h _ _ (e z)]
  intro p
  obtain ⟨P,φ,rfl⟩ := Prism.of_prime p
  erw [← point_map]
  apply (iff h _ _ _).mpr _ _
  change X.map φ (g.app z) = X.map φ (i.app z)
  rw [← g.naturality, ← i.naturality]
  exact eq P _

end Clear
end OAI.NumberTheory.Langlands.LatticeModifications.Rain
