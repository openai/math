module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Seal
public import OAI.NumberTheory.Langlands.SeamRecovery

/-! # Finiteness and real prices via seam recovery -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Bose Tensor Filter Topology Matrix Kronecker Classical
open scoped Ac

variable {K : Type} [Field K] {T : Thermal K} {A B D E : Row Wires}

variable [SheetAPI] [ForkAPI] [ClearAPI] [RecoveryAPI.{0}]
variable {J : ℝ}

namespace Scenario

variable (a : T.Scenario)

def recovers : a.bill.Recovery :=
  Classical.choice (RecoveryAPI.recovery _ a.bill_good)

lemma q_real (x y : T.charts A) (hJ : 0 < J) :
    a.q x.1 y.1 J ∈ Set.Ioo ⊥ ⊤ := by
  refine ⟨?_,(a.q_lt_top ..).mpr (a.finite .rfl x (aid _) y hJ)⟩
  have lo := lt_of_lt_of_le (Real.exp_pos _) (a.recovers.lower x y hJ)
  refine bot_lt_iff_ne_bot.mpr (fun e => ?_)
  rw [a.bill_Q _ _ hJ,e, rf_bot hJ] at lo
  exact lt_irrefl _ lo

lemma Q_exp (x y : T.charts A) (hJ : 0 < J) :
    a.bill.Q x y J = Real.exp ((a.q x.1 y.1 J).toReal / J) := by
  have e := a.q_real x y hJ
  rw [←rf_real, EReal.coe_toReal e.2.ne e.1.ne', a.bill_Q x y hJ]

lemma tends_Q (x y : T.charts A) (hJ : 0 < J) :
    Tendsto (fun i => Real.exp ((T.price x.1 y.1 J i (a.rep i)).toReal / J))
      omega.f (𝓝 (a.bill.Q x y J)) := by
  have e := a.q_real x y hJ
  rw [a.Q_exp x y hJ]
  exact (((EReal.tendsto_toReal e.2.ne e.1.ne').comp
    (a.tends_q ..)).div_const J).rexp

end Scenario

lemma uniform_price (x y : T.charts A) (hJ : 0 < J) :
    ∃ C : ℝ, ∀ᶠ i in omega.f, ∀ w, T.price x.1 y.1 J i w ∈ Set.Icc (↑(-C) : EReal) C := by
  obtain ⟨r,hr⟩ := (uniform_upper (fun a : T.Scenario => a.tends_q x.1 y.1 J)).mpr
    (fun a => (a.q_real x y hJ).2)
  obtain ⟨s,hs⟩ := (uniform_upper (f := fun i w => -T.price x.1 y.1 J i w)
      (fun a : T.Scenario => (a.tends_q x.1 y.1 J).neg)).mpr
      (fun a => by simpa using EReal.neg_strictAnti (a.q_real x y hJ).1)
  refine ⟨max r s,?_⟩
  filter_upwards [hr,hs] with i hx hy w
  refine ⟨?_, (hx w).trans (EReal.coe_le_coe_iff.mpr (le_max_left ..))⟩
  rw [EReal.coe_neg, EReal.neg_le]
  exact (hy w).trans (EReal.coe_le_coe_iff.mpr (le_max_right ..))

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
