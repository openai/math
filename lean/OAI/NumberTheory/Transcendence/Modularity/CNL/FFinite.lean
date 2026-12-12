module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.Normalization
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Finite Frobenius and finiteness of absolute differentials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Function IsLocalRing KaehlerDifferential

lemma finite_differential_of_finite (R : Type*) [CommRing R]
    {S T : Type*} [CommRing S] [CommRing T] [Algebra R T]
    (f : S →+* T) (hf : f.Finite) (h : ∀ x, D R T (f x) = 0) :
    Module.Finite T Ω[T⁄R] := by
  classical
  let := f.toAlgebra
  have : Module.Finite S T := hf
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := S) (M := T)
  refine ⟨s.image (D R T), top_unique ?_⟩
  rw [Finset.coe_image, ← span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Submodule.span S (s : Set T) := hs.symm ▸ Submodule.mem_top
  change D R T x ∈ Submodule.span T (D R T '' (s : Set T))
  induction hx using Submodule.span_induction with
  | mem _ h => exact Submodule.subset_span ⟨_, h, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | smul r _ _ k =>
      rw [Algebra.smul_def, show algebraMap S T = f from rfl, Derivation.leibniz, h, smul_zero, add_zero]
      exact Submodule.smul_mem _ _ k

variable (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A]
    (p : ℕ) [Fact p.Prime] [CharP A p]

theorem finite_frobenius : (frobenius A p).Finite := by
  have := isAdicComplete A
  refine finite_of_radical _ fun x hx ↦ Ideal.mem_radical_iff.mpr ⟨p, ?_⟩
  rw [← frobenius_def]
  exact Ideal.mem_map_of_mem _ hx

include p in
theorem finite_differential (R : Type*) [CommRing R] [Algebra R A] :
    Module.Finite A Ω[A⁄R] := by
  refine finite_differential_of_finite R _ (finite_frobenius A p) ?_
  intro x
  rw [frobenius_def, Derivation.leibniz_pow,
    ← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero, zero_smul]

end OAI.NumberTheory.Transcendence.Modularity.CNL
