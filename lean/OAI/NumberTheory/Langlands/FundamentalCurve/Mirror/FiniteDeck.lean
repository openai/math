module

public import OAI.NumberTheory.Langlands.ED.Torsion.Period
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Exhaustion by finite subgroups -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Filter

private theorem deck_torsion (x : DeckMod) :
    ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨p, rfl⟩ := red_surjective x
  refine ⟨p.re.den * p.im.den, mul_pos p.re.den_pos p.im.den_pos, ?_⟩
  rw [← map_nsmul, red_eq_zero, period_iff]
  refine ⟨⟨p.im.den * p.re.num, ?_⟩, ⟨p.re.den * p.im.num, ?_⟩⟩
  · rw [QuadraticAlgebra.re_smul, nsmul_eq_mul]
    push_cast
    rw [← p.re.den_mul_eq_num]
    ring
  · rw [QuadraticAlgebra.im_smul, nsmul_eq_mul]
    push_cast
    rw [← p.im.den_mul_eq_num, mul_assoc]

theorem deck_exhaust {I : Type} (U : UFrame I) [U.CI] :
    ∃ H : I → AddSubgroup DeckMod, (∀ i, Finite (H i)) ∧ ∀ x, ∀ᶠ i in U.f, x ∈ H i := by
  obtain ⟨g, hg⟩ := UFrame.CI.exists_tendsto U
  let : Countable P := Function.Surjective.countable
    (f := fun x : ℚ × ℚ => (⟨x.1, x.2⟩ : P)) (fun y => ⟨(y.re, y.im), rfl⟩)
  let : Countable DeckMod := red_surjective.countable
  obtain ⟨a, ha⟩ := exists_surjective_nat DeckMod
  refine ⟨fun i => AddSubgroup.closure (a '' Set.Iic (g i)), ?_, ?_⟩
  · intro i
    have := ((Set.finite_Iic (g i)).image a).to_subtype
    apply AddCommGroup.finite_of_fg_isAddTorsion
    intro x
    obtain ⟨n, hn, hx⟩ := deck_torsion x
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext hx⟩
  · intro x
    obtain ⟨n, rfl⟩ := ha x
    exact (hg.eventually (eventually_ge_atTop n)).mono fun i hi =>
      AddSubgroup.subset_closure ⟨n, hi, rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
