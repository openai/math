module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Ortho
public import OAI.NumberTheory.ShaFiniteness.Activation.Tally
public import OAI.NumberTheory.ShaFiniteness.Direct.Ortho

/-!
# Bundle costs for activation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Stage Obj Activation

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]

namespace WC.Bundle

variable (A : W.Bundle)

abbrev stock : Set A.obj.Cut := {X | A.Good X}

theorem base_stock : IsBasisLattice A.stock where
  supClosed _ x _ y := Good.sup x y
  infClosed _ x _ y := Good.inf x y
  top_mem := A.good_top
  bot_mem := A.good_bot

def debt (X : A.obj.Cut) := -A.price X

def balance (X : A.obj.Cut) := A.mass - A.price X

omit [W.Sound] in
theorem balance_eq : A.balance = deficit A.debt :=
  funext fun X => by simp [deficit, balance, debt, sub_eq_add_neg, add_comm]

theorem debt_bot : A.debt ⊥ = 0 := by simp [debt]

theorem debt_submod : ∀ X ∈ A.stock, ∀ Y ∈ A.stock,
    A.debt (X ⊓ Y) + A.debt (X ⊔ Y) ≤ A.debt X + A.debt Y := by
  intro X hx Y hy
  have hx : A.Good X := hx
  have hy : A.Good Y := hy
  rw [debt, debt, debt, debt, ← neg_add, ← neg_add, neg_le_neg_iff,
    ← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_add,
    ← hx.price, ← hy.price, ← (hx.sup hy).price, ← (hx.inf hy).price]
  exact A.supermod X Y

def Funded : Prop := ∀ X, A.deg X ≤ ↑A.mass

variable {A}

omit [W.Sound] in
theorem Funded.balance_nonneg (h : A.Funded) {X} (hx : A.Good X) : 0 ≤ A.balance X := by
  rw [balance, sub_nonneg, ← WithBot.coe_le_coe, ← hx.price]
  exact h X

theorem Funded.goodCost (h : A.Funded) : GoodCost A.stock A.debt where
  base := A.base_stock
  bot := A.debt_bot
  submod := A.debt_submod
  nonneg _ hx := by rw [← A.balance_eq]; exact h.balance_nonneg hx

theorem Funded.range_degree (h : A.Funded) {f} (hi : A.Integral A f)
    (hp : f*f = f) :
    0 ≤ A.price f.range := by
  rw [← Hom.map_top]
  have he := hi.price_split hp A.good_top le_top
  rw [top_inf_eq, price_top] at he
  have h := h.balance_nonneg hi.rational.ker
  rw [balance, he] at h
  linarith

end WC.Bundle

namespace Ortho

theorem separates {A : W.Bundle} {ι : Type} [Fintype ι] {p : ι → A.obj ⟶ₒ A.obj}
    (hp : Ortho p) (hi : ∀ i, A.Integral A (p i)) (h1 : ∑ i, p i = 1) :
    (hp.blocks h1).Separates A.stock A.debt where
  base := A.base_stock
  block_mem i := (hi i).rational.range
  bot := A.debt_bot
  submod := A.debt_submod
  sum_le_top := by
    simp [WC.Bundle.debt, blocks_block, hp.mass_eq_sum hi h1]

end Ortho

end OAI.NumberTheory.ShaFiniteness
