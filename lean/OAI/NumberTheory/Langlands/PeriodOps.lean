module

public import OAI.NumberTheory.Langlands.FRep

/-!
# Frobenius and monodromy on the period tensor

Basic definitions, including the φ-fixed subspace `DCrisFixed`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

variable [PeriodRings] (p : ℕ) [Fact p.Prime]
variable (E : Type) [Field E] [Algebra ℚ_[p] E]

namespace PT

variable (X : Type) [AddCommGroup X] [Module E X]

/-- Frobenius on the crystalline period tensor. -/
def crisPhi : Module.End E (PT ℚ_[p] E X (BCris p)) :=
  map LinearMap.id (BCris.phi p).toLinearMap

/-- Frobenius on the semistable period tensor. -/
def stPhi : Module.End E (PT ℚ_[p] E X (BSt p)) :=
  map LinearMap.id (BSt.phi p).toLinearMap

/-- Monodromy on the semistable period tensor. -/
def stMon : Module.End E (PT ℚ_[p] E X (BSt p)) :=
  map LinearMap.id (BSt.N p)

variable {p X}

@[simp] theorem crisPhi_tmul (x : X) (a : BCris p) :
    crisPhi p E X (tmul ℚ_[p] E x a) = tmul ℚ_[p] E x (BCris.phi p a) := rfl

@[simp] theorem stPhi_tmul (x : X) (a : BSt p) :
    stPhi p E X (tmul ℚ_[p] E x a) = tmul ℚ_[p] E x (BSt.phi p a) := rfl

@[simp] theorem stMon_tmul (x : X) (a : BSt p) :
    stMon p E X (tmul ℚ_[p] E x a) = tmul ℚ_[p] E x (BSt.N p a) := rfl

end PT

namespace FRep

variable {p E} {G : Type} [Group G] (X : FRep E G) (i : G →* Gp p)

/-- The space of φ-fixed crystalline periods, in the crystalline period tensor. -/
def DCrisFixed : Submodule E (PT ℚ_[p] E X (BCris p)) :=
  X.DCris i ⊓ LinearMap.ker (PT.crisPhi p E X - LinearMap.id)

theorem mem_DCrisFixed {x : PT ℚ_[p] E X (BCris p)} :
    x ∈ X.DCrisFixed i ↔ x ∈ X.DCris i ∧ PT.crisPhi p E X x = x := by
  rw [DCrisFixed, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]

end FRep
end OAI.NumberTheory.Langlands
