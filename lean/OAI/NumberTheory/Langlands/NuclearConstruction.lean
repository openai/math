module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Completed projective tensor product

Construction by completion of the algebraic tensor equipped with projective seminorm. For the
universal property and working API see `PTensor.NuclearBasic`. In particular we do not install this
seminorm on
the algebraic tensor product globally (where other norms like the Hilbert tensor norm may be in
use).

This is a binary analogue of Mathlib's projective seminorm on PiTensorProduct; a direct
construction from TensorProduct simplifies universes and heterogeneous types.
-/

noncomputable section

open scoped TensorProduct
open UniformSpace

namespace OAI.NumberTheory.Langlands

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace PTensor

/-- Costs of finite pure tensor decompositions. -/
@[expose] public def costs (t : E ⊗[𝕜] F) : Set ℝ :=
  {c | ∃ (n : ℕ) (x : Fin n → E) (y : Fin n → F), ∑ i, x i ⊗ₜ[𝕜] y i = t ∧ ∑ i, ‖x i‖ * ‖y i‖ = c}

public lemma tmul_mem_costs (x : E) (y : F) : ‖x‖ * ‖y‖ ∈ costs (x ⊗ₜ[𝕜] y) :=
  ⟨1, fun _ => x, fun _ => y, by simp, by simp⟩

lemma zero_mem_costs : 0 ∈ costs (0 : E ⊗[𝕜] F) :=
  ⟨0, fun _ => 0, fun _ => 0, by simp, by simp⟩

lemma add_mem_costs {s t : E ⊗[𝕜] F} {a b : ℝ}
    (ha : a ∈ costs s) (hb : b ∈ costs t) : a + b ∈ costs (s + t) := by
  obtain ⟨m, x, y, rfl, rfl⟩ := ha
  obtain ⟨n, x', y', rfl, rfl⟩ := hb
  refine ⟨m + n, Fin.append x x', Fin.append y y', ?_, ?_⟩ <;>
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma smul_mem_costs {t : E ⊗[𝕜] F} {a : ℝ} (ha : a ∈ costs t) (k : 𝕜) :
    ‖k‖ * a ∈ costs (k • t) := by
  obtain ⟨m, x, y, rfl, rfl⟩ := ha
  refine ⟨m, fun i => k • x i, y, ?_, ?_⟩
  · simp only [Finset.smul_sum, TensorProduct.smul_tmul']
  · simp only [norm_smul, Finset.mul_sum, mul_assoc]

public lemma costs_nonempty (t : E ⊗[𝕜] F) : (costs t).Nonempty := by
  induction t with
  | tmul x y => exact ⟨_, tmul_mem_costs x y⟩
  | add s t hs ht =>
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ht
    exact ⟨_, add_mem_costs ha hb⟩

lemma nonneg_costs (t : E ⊗[𝕜] F) : 0 ∈ lowerBounds (costs t) := by
  rintro _ ⟨-, -, -, -, rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

public lemma costs_bddBelow (t : E ⊗[𝕜] F) : BddBelow (costs t) :=
  ⟨_, nonneg_costs t⟩

public lemma le_mul_sInf_costs {t : E ⊗[𝕜] F} {c a : ℝ} (hc : 0 ≤ c)
    (h : ∀ b ∈ costs t, a ≤ c * b) : a ≤ c * sInf (costs t) := by
  rcases hc.eq_or_lt with rfl | hpos
  · obtain ⟨b, hb⟩ := costs_nonempty t
    simpa only [zero_mul] using h b hb
  · exact (div_le_iff₀' hpos).mp (le_csInf (costs_nonempty t)
      fun b hb => (div_le_iff₀' hpos).mpr (h b hb))

def projSemi : Seminorm 𝕜 (E ⊗[𝕜] F) :=
  Seminorm.ofSMulLE (fun t => sInf (costs t))
    (le_antisymm (csInf_le (costs_bddBelow _) zero_mem_costs)
      (le_csInf (costs_nonempty _) fun _ h => nonneg_costs _ h))
    (fun s t => sub_le_iff_le_add.mp (le_csInf (costs_nonempty _) fun a ha => by
      rw [sub_le_iff_le_add, add_comm a, ← sub_le_iff_le_add]
      exact le_csInf (costs_nonempty _) fun b hb => by
        rw [sub_le_iff_le_add, add_comm b]
        exact csInf_le (costs_bddBelow _) (add_mem_costs ha hb)))
    (fun k _ => le_mul_sInf_costs (norm_nonneg _) fun a ha =>
      csInf_le (costs_bddBelow _) (smul_mem_costs ha k))

end PTensor

local instance : SeminormedAddCommGroup (E ⊗[𝕜] F) :=
  PTensor.projSemi.toAddGroupSeminorm.toSeminormedAddCommGroup

local instance : NormedSpace 𝕜 (E ⊗[𝕜] F) where
  norm_smul_le a b := (map_smul_eq_mul PTensor.projSemi a b).le

variable (𝕜 E F) in
/-- The completed projective tensor product. -/
public def PTensor : Type _ := Completion (E ⊗[𝕜] F)

namespace PTensor

public section

@[inherit_doc] scoped notation:100 E:100 " ⊗π[" 𝕜 "] " F:101 => PTensor 𝕜 E F

@[no_expose] instance : NormedAddCommGroup (E ⊗π[𝕜] F) :=
  by unfold PTensor; infer_instance

@[no_expose] instance : NormedSpace 𝕜 (E ⊗π[𝕜] F) :=
  (inferInstance : NormedSpace 𝕜 (Completion (E ⊗[𝕜] F)))

instance : CompleteSpace (E ⊗π[𝕜] F) :=
  (inferInstance : CompleteSpace (Completion (E ⊗[𝕜] F)))

/-- Map from the algebraic to the completed tensor product. -/
def ofTensor : E ⊗[𝕜] F →ₗ[𝕜] E ⊗π[𝕜] F :=
  (Completion.toComplₗᵢ (𝕜 := 𝕜) (E := E ⊗[𝕜] F)).toLinearMap

lemma norm_ofTensor (t : E ⊗[𝕜] F) : ‖ofTensor t‖ = sInf (costs t) :=
  Completion.norm_coe t

variable (𝕜 E F) in
lemma denseRange_ofTensor : DenseRange (ofTensor (𝕜 := 𝕜) (E := E) (F := F)) :=
  Completion.denseRange_coe

end
end PTensor
end OAI.NumberTheory.Langlands
