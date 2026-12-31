module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Cash

/-!
# Hardy degrees are neutral
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Tender

open scoped Ac
open ArithmeticIntersections Arith Spindle Filter Topology

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y Z : Clear U R}
  {a b : Nozzle D X}

variable [NozzleAPI] [U.CI]

theorem Hard.degree_top (ha : Hard a) : a.degree ⊤ = 0 := by
  rw [a.degree_apply ha.valid.degreeOK]
  exact tendsto_nhds_unique (NozzleAPI.good a ha.valid).2.1 ha.score

theorem Hard.nonpos (ha : Hard a) (K) : a.degree K ≤ 0 := by
  obtain ⟨s,hs,_,hl⟩ := ha.settles.recover K
  have h := EReal.tendsto_coe.mpr ha.small
  rw [EReal.coe_zero] at h
  exact le_of_tendsto_of_tendsto hl h (hs.mono fun _ => le_tab a)

theorem Hard.capacity (ha : Hard a) (t : ℝ) :
    a.degree.capacity ⊤ t = max t 0 * len _ X := by
  have hr : rk (⊤ : Sb (Dye X)) = len _ X := Sb.rk_top _
  apply le_antisymm
  · refine Degree.capacity_le_of_forall _ fun K _ d hd => ?_
    have : d ≤ 0 := by exact_mod_cast hd.trans (ha.nonpos K)
    rw [← hr]
    exact (add_le_add this (mul_le_mul (le_max_left t 0) (rk_mono le_top)
      (rk_nonneg K) (le_max_right _ _))).trans_eq (zero_add _)
  · rcases le_total t 0 with h|h
    · rw [max_eq_right h, zero_mul]
      exact Degree.capacity_nonneg ..
    rw [max_eq_left h, ← hr]
    simpa using a.degree.le_capacity t le_rfl
      (show ((0 : ℝ) : EReal) ≤ a.degree ⊤ by rw [ha.degree_top, EReal.coe_zero])

theorem Soft.cash_nil (ha : Soft a) (t : ℝ) : cash a t [] = max t 0 * len _ X := by
  obtain ⟨b,h⟩ := ha
  rw [h.cash_eq, CutTilt.charges_nil, add_zero, h.hard.capacity]

theorem Soft.tendsto_tab (ha : Soft a) {t : ℝ} {t' : I → ℝ} (ht : Tendsto t' U.f (𝓝 t)) :
    Tendsto (fun i => tab a (t' i) i) U.f (𝓝 (max t 0 * len _ X)) := by
  simpa only [CutTilt.refMap_nil, pay_nil, ha.cash_nil] using
    ha.tendsto_pay [] (bare X) ht

end Tender
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
