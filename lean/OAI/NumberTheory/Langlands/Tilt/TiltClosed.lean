module

public import OAI.NumberTheory.Langlands.PerfectoidBasic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.Ainf
import OAI.NumberTheory.Langlands.Witt.Adic
import OAI.ArithmeticGeometry.Langlands.PadicAlg.Binomial
import OAI.ArithmeticGeometry.Langlands.RootCriterion

/-!
# Tilting preserves algebraic closedness

Integral polynomials have roots modulo the ball corresponding to p,
by algebraic closedness before tilting; use the approximate-root criterion.
-/

namespace OAI.NumberTheory.Langlands.Tilt

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K]

public lemma surjective_sharp : Function.Surjective (sharp (p := p) (A := K)) := by
  intro x
  choose f hf using fun y : K => IsAlgClosed.exists_pow_nat_eq y (Fact.out : p.Prime).pos
  exact ⟨⟨fun n => f^[n] x, fun n => by rw [Function.iterate_succ_apply', hf]⟩, rfl⟩

public lemma perfectoid_of_isAlgClosed : Perfectoid p K where
  approx x _ := by
    obtain ⟨y,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
    exact ⟨y, by rw [sub_self, norm_zero]; exact (PadicAlg.inv_pos_real p).le⟩
  deep := by
    obtain ⟨x, hx⟩ := surjective_sharp (p := p) (p : K)
    have e : ‖x‖ = (p : ℝ)⁻¹ := by rw [← norm_sharp, hx, PadicAlg.norm_p]
    have hx0 : x ≠ 0 := norm_pos_iff.mp (e.symm ▸ PadicAlg.inv_pos_real p)
    refine ⟨Units.mk0 x hx0, e, ?_⟩
    change ‖x⁻¹‖ = _
    rw [norm_inv, e, inv_inv]

public instance : IsAlgClosed (Tilt p K) := by
  have h := PadicAlg.pinv_lt_one p
  apply RootCriterion.Approx.isAlgClosed _ h
  · intro n
    have e : ‖(p : K)‖ = (p : ℝ)⁻¹ := by rw [PadicAlg.norm_p]
    obtain ⟨b,hb⟩ := RootCriterion.dense_bound (p : K)
      (e.symm ▸ PadicAlg.inv_pos_real p) (e.trans_lt h) n
    obtain ⟨b, rfl⟩ := surjective_sharp (p := p) b
    rw [norm_sharp, e] at hb
    exact ⟨b,hb⟩
  · refine RootCriterion.approx_of_quotient (Witt.modP (Ainf.theta p K)) ?_
      (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective h ?_
    · intro y
      obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨x,hx⟩ := surjective_sharp (p := p) (y : K)
      let a : unitBall (Tilt p K) :=
        ⟨x, by rw [mem_unitBall, ← norm_sharp, hx]; exact y.prop⟩
      have ha : sharpInt a = y := Subtype.ext hx
      exact ⟨a, by rw [Witt.modP_apply, Ainf.theta_teichmuller, ha]⟩
    · intro x
      rw [Witt.modP_eq_zero, Ainf.theta_teichmuller, PadicAlg.p_dvd]
      exact fun hx => (norm_sharp x.val).symm.trans_le hx

end OAI.NumberTheory.Langlands.Tilt
