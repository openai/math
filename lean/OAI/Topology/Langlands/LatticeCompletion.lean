module

public import Mathlib.Topology.UniformSpace.Completion
public import Mathlib.Order.Lattice
public import Mathlib.Topology.Order.Lattice

/-!
# Lattice structure on uniform completion

For any lattice with uniformly continuous meet and join.
-/

@[expose] public section

noncomputable section

namespace OAI.Topology.Langlands

namespace LatticeCompletion

open UniformSpace

variable {L : Type*} [Lattice L] [UniformSpace L]

/-- Uniformly continuous lattice operations. -/
class Uniform (L : Type*) [Lattice L] [UniformSpace L] : Prop where
  sup : UniformContinuous₂ ((· ⊔ ·) : L → L → L)
  inf : UniformContinuous₂ ((· ⊓ ·) : L → L → L)

variable [Uniform L]

section

local instance : Max (Completion L) := ⟨Completion.map₂ (· ⊔ ·)⟩
local instance : Min (Completion L) := ⟨Completion.map₂ (· ⊓ ·)⟩

local instance : ContinuousSup (Completion L) :=
  ⟨Completion.continuous_map₂ continuous_fst continuous_snd⟩
local instance : ContinuousInf (Completion L) :=
  ⟨Completion.continuous_map₂ continuous_fst continuous_snd⟩

theorem aux_sup (x y : L) : (x : Completion L) ⊔ y = ↑(x ⊔ y) :=
  Completion.map₂_coe_coe x y _ Uniform.sup

theorem aux_inf (x y : L) : (x : Completion L) ⊓ y = ↑(x ⊓ y) :=
  Completion.map₂_coe_coe x y _ Uniform.inf

scoped instance : Lattice (Completion L) := by
  refine Lattice.mk' (fun x y => ?_) (fun x y z => ?_) (fun x y => ?_)
    (fun x y z => ?_) (fun x y => ?_) (fun x y => ?_)
  · induction x,y using Completion.induction_on₂
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [aux_sup, aux_sup, sup_comm]
  · induction x,y,z using Completion.induction_on₃
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [aux_sup, aux_sup, aux_sup, aux_sup, sup_assoc]
  · induction x,y using Completion.induction_on₂
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [aux_inf, aux_inf, inf_comm]
  · induction x,y,z using Completion.induction_on₃
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [aux_inf, aux_inf, aux_inf, aux_inf, inf_assoc]
  · induction x,y using Completion.induction_on₂
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [aux_inf, aux_sup, sup_inf_self]
  · induction x,y using Completion.induction_on₂
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [aux_sup, aux_inf, inf_sup_self]

scoped instance : TopologicalLattice (Completion L) where

end

theorem coe_sup (x y : L) : ((x ⊔ y : L) : Completion L) = ↑x ⊔ ↑y :=
  (aux_sup ..).symm

theorem coe_inf (x y : L) : ((x ⊓ y : L) : Completion L) = ↑x ⊓ ↑y :=
  (aux_inf ..).symm

scoped instance [BoundedOrder L] : BoundedOrder (Completion L) where
  bot := ↑(⊥ : L)
  top := ↑(⊤ : L)
  bot_le x := by
    rw [← sup_eq_right]
    induction x using Completion.induction_on
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [← coe_sup, bot_sup_eq]
  le_top x := by
    rw [← sup_eq_right]
    induction x using Completion.induction_on
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [← coe_sup, sup_top_eq]

end LatticeCompletion

end OAI.Topology.Langlands
