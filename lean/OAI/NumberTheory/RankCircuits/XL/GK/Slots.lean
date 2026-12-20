module

public import OAI.NumberTheory.RankCircuits.XL.GK.Room
public import OAI.NumberTheory.RankCircuits.XL.North.CyclHat
public import OAI.NumberTheory.RankCircuits.XL.North.Global

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Auto North Analytic Analytic.FieldChart
open Filter Topology

variable {U : Subgroup GQ}

def Oversees (K : Subfield ℂ) (U : Subgroup GQ) : Prop :=
  ∀ σ : Gal(ℂ/ℚ), (∀ x ∈ K, σ x = x) → resC σ ∈ U

lemma Oversees.mono {K L : Subfield ℂ} (h : Oversees K U) (le : K ≤ L) : Oversees L U :=
  fun σ hσ => h σ fun _ hx => hσ _ (le hx)

lemma oversees_exists (hU : IsOpen (U : Set GQ)) :
    ∃ K : Subfield ℂ, NumberField K ∧ Oversees K U := by
  obtain ⟨E,hE,he⟩ := (krullTopology_mem_nhds_one_iff ..).mp (hU.mem_nhds (one_mem U))
  let f : QB →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ QB ℂ
  let L := E.map f
  have : FiniteDimensional ℚ L := (E.equivMap f).toLinearEquiv.finiteDimensional
  refine ⟨L.toSubfield,NumberField.of_module_finite ℚ L,
    fun σ hσ => he ((E.mem_fixingSubgroup_iff _).mpr fun x hx => arch.injective ?_)⟩
  rw [arch_resC]
  exact hσ _ ⟨x,hx,rfl⟩

lemma slot_fixed {N : ℕ} [NeZero N] {K : Subfield ℂ} (h : HasRoots K N)
    {σ : Gal(ℂ/ℚ)} (hσ : ∀ x ∈ K, σ x = x) :
    UnitHat.res N (cyclHat (resC σ)) = 1 := by
  have hz := (primitive_zeta (NeZero.ne N)).pow_eq_one
  apply Units.ext
  rw [Units.val_one,← Nat.cast_one]
  apply cyclHat_exponent
  rw [root_nat hz,pow_one]
  apply arch.injective
  rw [arch_resC]
  exact hσ _ (h _ (by rw [← map_pow,hz,map_one]))


def slot (i : GQ ⧸ U) : UnitHat := cyclHat i.out

lemma slot_exists (U : Subgroup GQ) (a : UnitHat) :
    ∃ (i : GQ ⧸ U) (σ : Gal(ℂ/ℚ)), resC σ ∈ U ∧ cyclHat (resC σ) * slot i = a := by
  obtain ⟨g,rfl⟩ := surjective_cyclHat a
  let i : GQ ⧸ U := g
  obtain ⟨σ,hσ⟩ := surjective_resC (i.out⁻¹ * g)
  refine ⟨i,σ,hσ.symm ▸ QuotientGroup.eq.mp i.out_eq,?_⟩
  rw [hσ, mul_comm, slot, ← map_mul, mul_inv_cancel_left]

end OAI.NumberTheory.RankCircuits.XL.GK
