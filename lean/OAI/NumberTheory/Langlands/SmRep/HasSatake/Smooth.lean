module

public import OAI.NumberTheory.Langlands.SatakeDefs
public import OAI.NumberTheory.Langlands.SmRep.Fixed

/-!
# Satake parameters of smooth representations

Hecke eigenrelations on the fixed subspace.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.SmRep

open MGL Satake

variable {n : ℕ} {K : Type} [NontriviallyNormedField K]
  [LocalFld K] [IsUltrametricDist K]

/-- The minuscule eigenrelations on fixed vectors. -/
structure HasSatake (π : SmRep (MGL n K)) (A : Multiset ℂ) : Prop where
  card : A.card = n
  hecke (r : ℕ) (hr : r ≤ n) {v : π} (hv : v ∈ π.fixed (maxK n K)) :
    ∑ W : Cell n K r, π.ρ W.rep v = eigen n K A r • v

variable {π σ : SmRep (MGL n K)} {A : Multiset ℂ}

lemma HasSatake.hasEigen (h : π.HasSatake A) (L : π →ₗ[ℂ] ℂ)
    {v : π} (hv : v ∈ π.fixed (maxK n K)) :
    HasEigen A (fun g => L (π.ρ g v)) where
  card := h.card
  right g k hk := by rw [map_mul, Module.End.mul_apply, hv k hk]
  hecke r hr g := by
    simp only [map_mul, Module.End.mul_apply]
    rw [← map_sum, ← map_sum, h.hecke _ hr hv, map_smul, map_smul, smul_eq_mul]

lemma HasSatake.of_injective (h : σ.HasSatake A) (f : π.Hom σ) (hf : Function.Injective f) :
    π.HasSatake A where
  card := h.card
  hecke r hr v hv := by
    apply hf
    simp only [map_sum, Hom.comm, map_smul]
    exact h.hecke _ hr (f.mem_fixed hv)

lemma HasSatake.iso (h : π.HasSatake A) (e : π.IsIso σ) : σ.HasSatake A := by
  obtain ⟨e⟩ := e
  exact h.of_injective e.symm.toHom e.symm.injective

end OAI.NumberTheory.Langlands.SmRep
