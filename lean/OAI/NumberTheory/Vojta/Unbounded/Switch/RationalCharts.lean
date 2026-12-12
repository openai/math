module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.AsymptoticBounds
public import OAI.NumberTheory.Vojta.Unbounded.Switch.DominationCriterion
public import OAI.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities
import OAI.NumberTheory.Vojta.Unbounded.Switch.AdmissibleSupport
import OAI.NumberTheory.Vojta.Unbounded.Switch.ExtendVolume
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Jacobian bounds on arbitrary rational charts

Valuative domination compares rational charts with generated ones
along a generic sequence. Its strictness clause restricts the penalty
to one step at a place where some chosen entry is a non-unit. We sum
over the active places and embed the rational function field in the
field of bounded-height elements.
-/

noncomputable section

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter

namespace OAI.NumberTheory.Vojta.Unbounded.Switch
namespace RationalCharts

variable {s : Stage} {I A : Type} (m : Menu s I A)

private lemma sum_score (i : s.ι) (S : Finset (Place (s.F i)))
    (out : ∀ v ∉ S, ∀ t ∈ m.tests, v.abv (s.ev t i) = 1)
    (sel : Place (s.F i) → A) :
    ∑ᶠ v : Place (s.F i), v.weight * m.score i v (sel v) =
      ∑ v ∈ S, v.weight * (loc m.scale i v + m.score i v (sel v)) := by
  have scale : ∑ v ∈ S, v.weight * loc m.scale i v = 0 := by
    refine Eq.trans ?_ (Place.product_formula (s.ev m.scale i))
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro v hv
    by_contra h
    exact hv (by simp [loc, out v h _ m.mem_scale])
  simp_rw [mul_add, Finset.sum_add_distrib, scale, zero_add]
  refine finsum_eq_sum_of_support_subset _ ?_
  intro v hv
  by_contra h
  apply hv
  dsimp only
  rw [Menu.score, out v h _ (m.mem_J _), Real.log_one, ArithmeticJacobian.penalty_of_unit, sub_zero, mul_zero]
  exact fun k => out v h _ (m.mem_f _ k)

private lemma bound [Fintype I] [DecidableEq I] [Finite A]
    (hd : ValuativeDominationCriterion) (hg : s.GeneratedJacobianBound) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in s.u, ∀ sel : Place (s.F i) → A,
      ∑ᶠ v : Place (s.F i), v.weight * m.score i v (sel v) ≤ ε * s.H i := by
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨c, S, hc, hS, active, outside, slack⟩ := m.exists_admissible_support hδ
  obtain ⟨J, gen, compare⟩ := m.exists_comparison hc hd
  filter_upwards [outside, slack, compare, hg I m.x m.independent J gen S hS _ hδ]
    with i out hw hc' hj sel
  choose j mem h using hc'
  rw [sum_score m i (S i) out]
  refine le_trans (Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left
    (h v (sel v) (active _ v hv)) v.weight_pos.le)) ?_
  simp_rw [mul_add, mul_left_comm _ (2 : ℝ), Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (add_le_add (hj j mem) (mul_le_mul_of_nonneg_left hw (by norm_num))).trans_eq (by ring)

private lemma factors (s : Stage) {K : Type} [Field K] [CharZero K]
    (φ : K →+* Ultrafield s.u s.F)
    (hφ : ∀ x : K, ∃ C, ∀ᶠ i in s.u, height ((φ x).rep i) ≤ C * s.H i) :
    ∃ ψ : K →ₐ[ℚ] s.K, ∀ x : K, (φ x).rep = s.ev (ψ x) := by
  choose f hf using fun x => s.inc_range.mpr (hφ x)
  let g : K →+* s.K := {
    toFun := f
    map_one' := s.inc.injective (by simp [hf])
    map_zero' := s.inc.injective (by simp [hf])
    map_mul' := fun _ _ => s.inc.injective (by simp [hf])
    map_add' := fun _ _ => s.inc.injective (by simp [hf])
  }
  exact ⟨g.toRatAlgHom, fun x => by rw [← hf x]; rfl⟩

end RationalCharts

public theorem rationalJacobianBound_of_generated (hd : ValuativeDominationCriterion)
    (hg : ∀ s : Stage, NegligibleFieldCost s.u s.H s.F → s.GeneratedJacobianBound) :
    RationalJacobianBound := by
  intro ι K F _ _ _ _ _ u H hlim cheap φ hφ I _ _ x hx top b A _ _ f hf J hJ hJ0 ε hε
  let s : Stage := { F := F, u := u, H := H, tends := hlim, ι := ι }
  obtain ⟨ψ, hψ⟩ := RationalCharts.factors s φ hφ
  obtain ⟨m, hmf, hmJ⟩ := RationalCharts.exists_menu ψ x hx top b f hf J hJ hJ0
  have good := RationalCharts.bound m hd (hg s cheap) hε
  simp only [RationalCharts.Menu.score, hmJ, hmf, Function.comp_apply, ← hψ] at good
  exact good

end OAI.NumberTheory.Vojta.Unbounded.Switch
