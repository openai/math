module

public import OAI.NumberTheory.Langlands.Prism.PrismLayer
public import OAI.NumberTheory.Langlands.Prism.PrismBill
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.BTBasic

/-! # Billing positive shifts -/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Prism

variable {X L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X} (R : Prism L o)


theorem send_mem {F : Score L} {a b} (h : F.InRange a b) :
    R.send F ∈ Set.Icc (shift o a) (shift o b) :=
  let hx := R.sends_bounded h.bounded
  ⟨(R.sends_constant _).mono hx h.1, hx.mono (R.sends_constant _) h.2⟩

theorem J_bill {F : Score L} {a b} (h : F.InRange a b) (hab : a ≤ b) (u) :
    R.J (.ind u) (R.send F) = a * rk u + R.bill (F.addConst (-a)) u := by
  have h' := h.addConst (-a)
  rw [add_neg_cancel] at h'
  have e := R.shift_strip a b (-a) u
  rw [add_neg_cancel] at e
  obtain ⟨hl,hh⟩ := R.send_mem h
  rw [R.J_ind hab hl hh, R.fee_evaluate, R.bill_eq (by linarith) h',
    ((R.sends_bounded h.bounded).addConst _).send_eq, ← e, ← shift_inf,
    rk_shift, rk_shift, inf_comm]
  ring

theorem J_eq_bill {F : Score L} (hf : F.Bounded) (hn : 0 ≤ F) (u) :
    R.J (.ind u) (R.send F) = R.bill F u := by
  obtain ⟨H,hH,-,hh⟩ := hf.exists_inRange
  simpa using R.J_bill ⟨hn,hh⟩ hH u

end OAI.NumberTheory.Langlands.Prism
