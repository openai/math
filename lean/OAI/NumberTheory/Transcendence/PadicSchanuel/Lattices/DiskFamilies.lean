module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ColumnCosts
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Shear

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# One-parameter shears on disks

These matrix families are used to compare the volumes of presentations.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Shear`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Matrix Classical

variable {X : Type}

namespace Sail

variable (p q : PP X)

/-! On the boundary, the family (up to unimodular row operations) is
also obtainable by column operations from the tip. -/

lemma cost_spinₚ {E : Matrix q.portLayout.port p.portLayout.port ℂ} {t a : ℝ} (ht : 0 < t)
    (hc : ValuedColumnCost t p.portLayout q.portLayout E a) {z : ℂ} (hz : ν z = 1) :
    ValuedColumnCost t (portLayout p q) (portLayout p q) (spin p q E z)
      (a + (2 * (p.portLayout.rad + q.portLayout.rad) + t)) := by
  have h := (ValuedColumnCost.one t (portLayout p q)).add
    ((((ValuedColumnCost.tagIn t (legs p q) true).mul hc).mul (ValuedColumnCost.tagOut t (legs p q) false)).smul
      (show ν (z⁻¹) ≤ 1 by simp [hz])) ht
  rw [zero_add, add_zero, max_eq_right hc.nonneg, max_self] at h
  exact h.mono ht (by gcongr; exact rad_le p q)

variable [DecidableEq X]

variable [Fintype X]

lemma boundaryₚ {E : Matrix q.portLayout.port p.portLayout.port ℂ} {t a : ℝ} (ht : 0 < t)
    (hc : ValuedColumnCost t p.portLayout q.portLayout E a) (h : p.Action q 1 E)
    {z : ℂ} (hz : ν z = 1) :
    ∃ turn : Matrix (Rows p q) (Rows p q) ℂ,
      Surj turn ∧ ν turn.det = 1 ∧
      ∃ spin, ValuedColumnCost t (portLayout p q) (portLayout p q) spin
        (a + (2 * (p.portLayout.rad + q.portLayout.rad) + t)) ∧
        tipMatrix p q * spin = turn * matrix p q z := by
  obtain ⟨C,hC⟩ := correction p q h
  have hz' : z ≠ 0 := by rintro rfl; simp at hz
  refine ⟨turn p q C z, ?_, by simp [det_turn,hz], spin p q E z,
    cost_spinₚ p q ht hc hz, spin_eq p q hC hz'⟩
  rw [Surj, mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det, det_turn]
  exact (isUnit_iff_ne_zero.mpr hz').inv.pow _

end Sail

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
