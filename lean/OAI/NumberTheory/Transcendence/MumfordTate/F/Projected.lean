module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.Cr
public import OAI.NumberTheory.Transcendence.Groups.RSys.Proj
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Two lemmas on crystalline Frobenius in Betti coordinates

It is preserved by the group projection maps, and gives the same traces
as in de Rham coordinates.
-/

public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix MumfordTate Arith.Local Filter

variable {K : IntermediateField ℚ ℂ}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : Sys K n} {Y : Sys K m} {φ : Phi}
  {p : Nat.Primes} {ι : qbar →+* PadicAlgCl p}

variable (X Y) in
lemma crBetti_mem_joint (hf : Fixes (φ.over K p ι) K) :
    (X.crBetti φ p ι, Y.crBetti φ p ι) ∈ X.joint Y := by
  rw [mem_joint, ← sum_crBetti]
  exact (X.sum Y).crBetti_mem_group _ _ _ hf

lemma GeneratedBy.rep_crBetti (h : X.GeneratedBy Y) (hf : Fixes (φ.over K p ι) K) :
    h.rep ⟨_, Y.crBetti_mem_group _ _ _ hf⟩ = X.crBetti φ p ι :=
  h.proj_eq_iff.mpr (crBetti_mem_joint X Y hf)

lemma GeneratedBy.rep_rho (h : X.GeneratedBy Y) (ℓ σ) :
    h.rep ⟨_, Y.rho_mem_group ℓ σ⟩ = X.rho ℓ σ :=
  congrArg Subtype.val (h.proj_T (.et ℓ σ))

variable (X φ p ι) in
lemma trace_crBetti_mul (C : Matrix n n ℂ) :
    ((X.crBetti φ p ι).val * C).trace = ((X.cr φ p ι).val * X.dR X C).trace := by
  unfold crBetti dR
  rw [Units.val_mul, Units.val_mul]
  simp only [mul_assoc]
  rw [trace_mul_comm]
  simp only [mul_assoc]

lemma TraceAgreement.trace_crBetti (h : X.TraceAgreement φ)
    {C : Matrix n n ℂ} (hC : X.IsHom X C) :
    ∀ᶠ p in cofinite, ∀ ι, ∃ r : ℚ, ((X.crBetti φ p ι).val * C).trace = r ∧
      ∀ ℓ, ℓ ≠ p → ∀ σ, IsGeoFrobK K ι σ → ((X.rho ℓ σ).val * C).trace = r := by
  filter_upwards [h C hC] with p hp ι
  obtain ⟨f, hc, he⟩ := hp ι
  have key {M : Matrix n n ℂ} (h : M.charpoly = f.map (algebraMap ℚ ℂ)) :
      M.trace = ((-f.nextCoeff : ℚ) : ℂ) := by
    rw [trace_eq_neg_charpoly_nextCoeff, h, Polynomial.nextCoeff_map (algebraMap ℚ ℂ).injective,
      ← map_neg, eq_ratCast]
  rw [trace_crBetti_mul]
  exact ⟨_, key hc, fun ℓ hℓ σ hσ => key (he ℓ hℓ σ hσ)⟩

end OAI.NumberTheory.Transcendence.Groups.RSys
