module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roster
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPostmark
import OAI.NumberTheory.Langlands.LatticeModifications.Hecke
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Assembling an integral over the group of changes of marking. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Wall MeasureTheory Set
set_option autoImplicit false

variable {G : Ground} {a : ℕ}

abbrev Pegs (G : Ground) (a : ℕ) := Postmark G.p G.k G.n G.σ a
abbrev ringK (G : Ground) : Set G.J := (J.unit G.p G.k G.n G.σ : Set _)

/-- Reading a function at markings `j` by the incidence on peg ζ
when ζ admits j⁻¹ as a seal (peg represented by j⁻¹-path).
Off these peg terms there is no incidence. -/
structure Pegged (c : Pegs G a → ℂ) (r : G.J → ℂ) : Prop where
  off (j) : ¬ (j⁻¹).gauge.Bounded a → r j = 0
  onPeg (j ζ) : ζ.Seal j⁻¹ → r j = c ζ

namespace Pegged

open Topology.Langlands

variable {c : Pegs G a → ℂ} {r : G.J → ℂ}

theorem exists_peg (c : Pegs G a → ℂ) : ∃ r, Pegged c r := by
  classical
  let b (j : G.J) := ∃ ζ : Pegs G a, ζ.Seal j⁻¹
  refine ⟨fun j => if h : b j then c h.choose else 0, ?_, ?_⟩
  · exact fun _ nh => dite_eq_right (fun hb => nh (Postmark.exists_seal_iff.mp hb))
  · intro j ζ h
    have hb : b j := ⟨ζ,h⟩
    rw [dite_eq_left hb, Postmark.Seal.unique hb.choose_spec h]

/-- The peg domains are right cosets of K. -/
private def piece (ζ : Pegs G a) : Set G.J :=
  {j | ζ.Seal j⁻¹}

private lemma pieces [Fintype (Pegs G a)] (p : Pegged c r) (f : G.J → ℂ)
    (j : G.J) : f j * r j =
      ∑ ζ, (piece ζ).indicator (fun k => c ζ * f k) j := by
  classical
  by_cases h : (j⁻¹).gauge.Bounded a
  · obtain ⟨ζ, hz⟩ := Postmark.exists_seal_iff.mpr h
    rw [Finset.sum_eq_single_of_mem ζ (Finset.mem_univ _)]
    · rw [indicator_of_mem (show j ∈ piece ζ from hz), p.onPeg j ζ hz, mul_comm]
    · exact fun i _ ne => indicator_of_notMem (show j ∉ piece i from
        fun hb => ne (hz.unique hb).symm) _
  · rw [p.off j h, mul_zero]
    exact (Finset.sum_eq_zero fun ζ _ => indicator_of_notMem
      (show j ∉ piece ζ from fun hb => h (Postmark.Seal.bounded hb)) _).symm

variable [PostmarkAPI G.p G.k G.n G.E]

private lemma shift {ζ : Pegs G a} {j : G.J} (hz : ζ.Seal j) (k : G.J) :
    k * j⁻¹ ∈ piece ζ ↔ k ∈ ringK G := by
  change ζ.Seal (k * j⁻¹)⁻¹ ↔ k ∈ J.unit ..
  rw [hz.iff, mul_inv_rev, inv_inv, inv_mul_cancel_left, Subgroup.inv_mem_iff]

variable [G.Valid]

private lemma zone (ζ : Pegs G a) :
    IsCompact (piece ζ) ∧ MeasurableSet (piece ζ) := by
  obtain ⟨j,hz⟩ := PostmarkAPI.exists_seal ζ
  have key : ∀ k, k ∈ piece ζ ↔ k * j ∈ ringK G :=
    fun k => by simpa only [mul_inv_cancel_right] using shift hz (k * j)
  have eq : piece ζ = (Homeomorph.mulRight j) ⁻¹' ringK G := Set.ext key
  rw [eq]
  have co : IsCO (J.unit G.p G.k G.n G.σ) := J.Valid.co
  exact ⟨(Homeomorph.isCompact_preimage _).mpr co.isCompact,
    (co.isOpen.preimage (Homeomorph.continuous _)).measurableSet⟩

private lemma bill {ζ : Pegs G a} {j} (hz : ζ.Seal j) (f : G.J → ℂ) (y : ℂ) :
    ∫ k, (piece ζ).indicator (fun k => y * f k) k ∂G.Haar =
      y * ∫ k in ringK G, f (k * j⁻¹) ∂G.Haar := by
  classical
  rw [← integral_mul_right_eq_self _ j⁻¹, ← integral_const_mul]
  have m : MeasurableSet (ringK G) := J.Valid.co.isOpen.measurableSet
  rw [← integral_indicator m]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k => ?_
  dsimp
  by_cases h : k ∈ ringK G
  · rw [indicator_of_mem ((shift hz k).mpr h), indicator_of_mem h]
  · rw [indicator_of_notMem ((shift hz k).not.mpr h), indicator_of_notMem h]

theorem add_up [Fintype (Pegs G a)] (p : Pegged c r)
    (f : G.J → ℂ) (hf : Continuous f) (j : Pegs G a → G.J)
    (hj : ∀ ζ, Postmark.Seal ζ (j ζ)) :
    Integrable (fun k => f k * r k) G.Haar ∧
      ∫ k, f k * r k ∂G.Haar =
        ∑ ζ, c ζ * ∫ k in ringK G, f (k * (j ζ)⁻¹) ∂G.Haar := by
  have h (ζ : Pegs G a) :
      Integrable ((piece ζ).indicator (fun k => c ζ * f k)) G.Haar :=
    (integrable_indicator_iff (zone ζ).2).mpr
      ((continuous_const.mul hf).continuousOn.integrableOn_compact (zone ζ).1)
  simp_rw [p.pieces f]
  refine ⟨integrable_finsetSum _ (fun ζ _ => h ζ), ?_⟩
  rw [integral_finsetSum _ (fun ζ _ => h ζ)]
  exact Finset.sum_congr rfl fun ζ _ => bill (hj ζ) f _


end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Pegged

