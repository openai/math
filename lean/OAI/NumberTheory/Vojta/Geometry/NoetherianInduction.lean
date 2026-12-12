module

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

/-! # Uniform bounds by Noetherian dévissage -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace OAI.NumberTheory.Vojta.Geometry

/-- If a uniform bound is achievable generically on each irreducible closed subset
not contained in B, it is achievable everywhere off a single closed subset of B. -/
lemma noetherian_bound {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    {B : Set X} {ι : Type*} [SemilatticeSup ι] [Nonempty ι]
    (P : X → ι → Prop) (mono : ∀ x, Monotone (P x))
    (step : ∀ Z, IsClosed Z → IsIrreducible Z → ¬ Z ⊆ B →
      ∃ T, IsClosed T ∧ ¬ Z ⊆ T ∧ ∃ i, ∀ x ∈ Z, x ∉ T → P x i) :
    ∃ E, IsClosed E ∧ E ⊆ B ∧ ∃ i, ∀ x, x ∉ E → P x i := by
  suffices ∀ Z : Closeds X, ∃ E, IsClosed E ∧ E ⊆ B ∧ ∃ i, ∀ x ∈ (Z : Set X), x ∉ E → P x i by
    simpa using this ⊤
  intro Z
  induction Z using WellFoundedLT.induction with
  | ind Z ih =>
    by_cases h : (Z : Set X) ⊆ B
    · exact ⟨Z, Z.isClosed, h, Classical.arbitrary _, fun _ hx hn ↦ (hn hx).elim⟩
    have rec' (T : Set X) (ht : IsClosed T) (hn : ¬ (Z : Set X) ⊆ T) :=
      ih ⟨_, Z.isClosed.inter ht⟩ (lt_of_le_not_ge Set.inter_subset_left
        (fun e ↦ hn fun _ hx ↦ (e hx).2))
    by_cases hp : IsPreirreducible (Z : Set X)
    · have hz : (Z : Set X).Nonempty := (Set.sdiff_nonempty.mpr h).mono Set.sdiff_subset
      obtain ⟨T, ht, hn, i, hi⟩ := step Z Z.isClosed ⟨hz, hp⟩ h
      obtain ⟨E, he, he', j, hj⟩ := rec' T ht hn
      refine ⟨E, he, he', i ⊔ j, fun x hx hx' ↦ ?_⟩
      by_cases hxT : x ∈ T
      · exact mono x le_sup_right (hj x ⟨hx, hxT⟩ hx')
      · exact mono x le_sup_left (hi x hx hxT)
    rw [isPreirreducible_iff_isClosed_union_isClosed] at hp
    push Not at hp
    obtain ⟨T, T', ht, ht', hle, hn, hn'⟩ := hp
    obtain ⟨E, he, heB, i, hi⟩ := rec' T ht hn
    obtain ⟨E', he', heB', j, hj⟩ := rec' T' ht' hn'
    refine ⟨_, he.union he', Set.union_subset heB heB', i ⊔ j, fun x hx hx' ↦ ?_⟩
    rcases hle hx with hxT | hxT
    · exact mono x le_sup_left (hi x ⟨hx, hxT⟩ (fun h ↦ hx' (.inl h)))
    · exact mono x le_sup_right (hj x ⟨hx, hxT⟩ (fun h ↦ hx' (.inr h)))

open Scheme.IdealSheafData

lemma exists_closed_subvar {X : Scheme.{0}} {Z : Set X} (hz : IsClosed Z) (hi : IsIrreducible Z) :
    ∃ (Y : Scheme.{0}) (i : Y ⟶ X), IsIntegral Y ∧ IsClosedImmersion i ∧ Set.range i = Z := by
  exact ⟨_, (vanishingIdeal (⟨Z, hz⟩ : Closeds X)).subschemeι, integral_vanishingIdeal hi,
    inferInstance, by simp⟩

/-- Scheme version of `noetherian_bound`: test generically on integral closed
subvarieties. Used to descend to the full geometric open in the exceptional
locus theorem, the height bound B and the finiteness C. -/
lemma globalize {X : Scheme.{0}} [NoetherianSpace X] {ι : Type*} [SemilatticeSup ι] [Nonempty ι]
    (B : Set X) (P : X → ι → Prop) (mono : ∀ x, Monotone (P x))
    (step : ∀ {Y : Scheme.{0}} [IsIntegral Y] (f : Y ⟶ X) [IsClosedImmersion f],
      f ⁻¹' B ≠ Set.univ → ∃ T, IsClosed T ∧ T ≠ Set.univ ∧ ∃ i, ∀ y ∉ T, P (f y) i) :
    ∃ E, IsClosed E ∧ E ⊆ B ∧ ∃ i, ∀ x, x ∉ E → P x i := by
  refine noetherian_bound P mono ?_
  intro Z hc hi hn
  obtain ⟨Y, f, _, _, rfl⟩ := exists_closed_subvar hc hi
  obtain ⟨T, ht, ne, i, h⟩ := step f (mt Set.preimage_eq_univ_iff.mp hn)
  refine ⟨_, f.isClosedEmbedding.isClosedMap T ht, ?_, i, ?_⟩
  · rwa [← Set.preimage_eq_univ_iff, Set.preimage_image_eq _ f.isClosedEmbedding.injective]
  · rintro _ ⟨y, rfl⟩ hy
    exact h y (fun h => hy ⟨_, h, rfl⟩)

end OAI.NumberTheory.Vojta.Geometry
