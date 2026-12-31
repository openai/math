module

public import OAI.NumberTheory.Langlands.AG.PerfectionBasic
public import OAI.NumberTheory.Langlands.AG.SpaceOpen
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-!
# A perfect cover of a closed set
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open AG _root_.CategoryTheory Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p]

-- Refinement of exists_perfect_homeomorph; adapting proof in AG.PerfectionPoint.
private lemma cover (A : CommAlgCat.{0} k) :
    ∃ (B : CommAlgCat.{0} k) (_ : PerfectRing B p) (φ : A ⟶ B),
      Function.Surjective (primeMap φ) ∧ ∀ x : B, ∃ n : ℕ, ∃ y, φ y = x ^ (p ^ n) := by
  cases subsingleton_or_nontrivial A
  · exact ⟨A, ⟨Function.bijective_of_subsingleton _⟩, 𝟙 _, Function.surjective_id,
      fun x => ⟨0, x, Subsingleton.elim ..⟩⟩
  have := ZeroCast.charP A p
  let r := PerfectClosure.of A p
  let := (r.comp (algebraMap k A)).toAlgebra
  let φ : A ⟶ CommAlgCat.of k (PerfectClosure A p) :=
    CommAlgCat.ofHom ({ r with commutes' := fun _ ↦ rfl } :
      A →ₐ[k] PerfectClosure A p)
  have h (x : PerfectClosure A p) : ∃ n : ℕ, ∃ y, r y = x ^ (p ^ n) := by
    obtain ⟨⟨n, a⟩, rfl⟩ := PerfectClosure.mk_surjective A p x
    exact ⟨n, a, by rw [← iterate_frobenius, PerfectClosure.iterate_frobenius_mk]⟩

  refine ⟨_, inferInstanceAs (PerfectRing (PerfectClosure A p) p), φ,
    (PrimeSpectrum.isHomeomorph_comap r ?_ ?_).surjective, h⟩
  · intro x
    obtain ⟨n, hn⟩ := h x
    exact ⟨_, pow_pos (Fact.out : p.Prime).pos _, hn⟩
  · intro x hx
    obtain ⟨n, e⟩ := (PerfectClosure.mk_eq_iff A p (0,x) (0,0)).mp hx
    have : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    rw [mem_nilradical]
    exact ⟨p ^ n, by simpa only [iterate_frobenius, zero_add, zero_pow this] using e⟩

lemma cover_closed {A : CommAlgCat.{0} k} {W : Set (Spec A).Pt} (hw : IsClosed W) :
    ∃ (B : CommAlgCat.{0} k) (_ : PerfectRing B p) (φ : A ⟶ B),
      Set.range (ptMap (Spec.map φ)) = W ∧ ∀ x : B, ∃ n : ℕ, ∃ y, φ y = x ^ (p ^ n) := by
  let I := PrimeSpectrum.vanishingIdeal (ptSpec A '' W)
  let q : A ⟶ CommAlgCat.of k (_ ⧸ I) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
  obtain ⟨B, _, φ, h, r⟩ := cover p (CommAlgCat.of k (_ ⧸ I))
  refine ⟨_, inferInstance, q ≫ φ, ?_, fun x => ?_⟩
  · rw [range_ptMap_Spec_map, show primeMap (q ≫ φ) = primeMap q ∘ primeMap φ
      from funext (primeMap_comp q φ), Set.range_comp, h.range_eq, Set.image_univ]
    change _ ⁻¹' Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = W
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      ((ptSpec A).isClosedMap _ hw).closure_eq,
      Set.preimage_image_eq _ (ptSpec A).injective]
  · obtain ⟨n, y, e⟩ := r x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨n, y, e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
