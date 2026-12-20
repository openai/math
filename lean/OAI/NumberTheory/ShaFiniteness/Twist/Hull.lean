module

public import OAI.NumberTheory.ShaFiniteness.Twist.Fixer
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Normal closure in the ambient field
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open IntermediateField

def hull (K : Amb) : Amb := normalClosure ℚ K ℂ

lemma le_hull (K : Amb) : K ≤ hull K := le_normalClosure _

variable (K : Amb) [NumberField K]

instance : NumberField (hull K) := by
  unfold hull
  exact NumberField.of_module_finite ℚ _

instance : IsGalois ℚ (hull K) := by
  have hn : IsNormalClosure ℚ K (hull K) :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure fun _ => IsAlgClosed.splits _
  have : Normal ℚ (hull K) := hn.normal
  exact .mk

lemma hull_le {L : Amb} :
    hull K ≤ L ↔ ∀ g : AutC, ∀ x ∈ K, g x ∈ L := by
  rw [hull, normalClosure_le_iff]
  refine ⟨fun h g x hx => h (embC K g) ⟨⟨x,hx⟩,rfl⟩, fun h j => ?_⟩
  obtain ⟨g,rfl⟩ := embC_surjective K j
  rintro _ ⟨x,rfl⟩
  exact h g _ x.property

lemma fixes_hull {g : AutC} :
    Fixes g (hull K) ↔ ∀ h : AutC, ∀ x ∈ K, g (h x) = h x := by
  simp [fixes_iff_le, hull_le, mem_invariants]


lemma isGalois_of_stable (h : ∀ g : AutC, ∀ x ∈ K, g x ∈ K) : IsGalois ℚ K := by
  rw [show K = hull K from (le_hull _).antisymm ((hull_le _).mpr h)]
  infer_instance

lemma isGalois_of_conj (h : ∀ g f : AutC, Fixes f K → Fixes (g⁻¹ * f * g) K) :
    IsGalois ℚ K := by
  apply isGalois_of_stable
  intro g x hx
  apply mem_iff_fixed.mpr
  intro f hf
  exact (g.apply_symm_apply (f (g x))).symm.trans (congrArg g (h g f hf x hx))

omit [NumberField K] in
lemma map_mem_galois [IsGalois ℚ K] (g : AutC) {x} (hx : x ∈ K) : g x ∈ K := by
  have : Normal ℚ K := inferInstance
  rw [← @AlgHom.fieldRange_of_normal _ _ _ _ _ K this (embC K g)]
  exact ⟨⟨x,hx⟩,rfl⟩

lemma hull_min {L : Amb} [IsGalois ℚ L] (h : K ≤ L) :
    hull K ≤ L :=
  (hull_le _).mpr fun g _ hx => map_mem_galois L g (h hx)

end OAI.NumberTheory.ShaFiniteness
