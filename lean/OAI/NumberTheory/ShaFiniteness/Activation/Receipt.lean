module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Modify
public import OAI.NumberTheory.ShaFiniteness.Activation.Balance

/-!
# Cost relative to one lattice, measured on another
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle
open OAI.NumberTheory.HeckeWeil.AR Stage Obj Filter Activation

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A : W.Bundle) (L : A.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v)

def receipt (X : A.obj.Cut) := A.mass - (A.modify L h).price X

def tax (X : A.obj.Cut) := A.price X - (A.modify L h).price X

omit [W.Sound] in
theorem receipt_eq :
    A.receipt L h = fun X => deficit A.debt X + A.tax L h X :=
  funext fun X => by rw [← A.balance_eq, balance, tax, receipt]; ring

omit [W.Sound] in
theorem price_modify_sum (I : Finset V) (hs : ∀ v ∉ I, L v = A.base v)
    {X} (hx : A.Good X) :
    (A.modify L h).price X =
      A.price X + ∑ v ∈ I, wt v * (A.red v X).idx (L v) (A.base v) := by
  apply price_eq
  rw [A.deg_modify_sum _ _ I hs, hx.price, WithBot.coe_add]

omit [W.Sound] in
theorem price_modify_diff (N : A.Bases) (j : ∀ᶠ v in cofinite, N v = A.base v)
    (I : Finset V) (hs : ∀ v ∉ I, L v = N v) {X} (hx : A.Good X) :
    (A.modify L h).price X =
      (A.modify N j).price X + ∑ v ∈ I, wt v * (A.red v X).idx (L v) (N v) :=
  (A.modify N j).price_modify_sum L ((h.and j).mono (fun _ e => e.1.trans e.2.symm)) I hs
    (A.good_modify.mpr hx)

omit [W.Sound] in
theorem tax_eq_sum (I : Finset V) (hs : ∀ v ∉ I, L v = A.base v)
    {X} (hx : A.Good X) :
    A.tax L h X = ∑ v ∈ I, wt v * (A.red v X).idx (A.base v) (L v) :=
  sub_eq_iff_eq_add'.mpr <| A.price_modify_diff _ (Eventually.of_forall fun _ => rfl)
    L h I (fun v hv => (hs v hv).symm) hx

omit [W.Sound] in
theorem tax_mono (hl : L ≤ A.base) : MonotoneOn (A.tax L h) A.stock := by
  intro X hx Y hy he
  let I := (mem_cofinite.mp h).toFinset
  have hs : ∀ v ∉ I, L v = A.base v := by simp [I]
  rw [A.tax_eq_sum _ _ I hs hx, A.tax_eq_sum _ _ I hs hy]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (Tower.Sub.idx_mono (A.red_mono v he) (hl v)) (W.pos v).le

theorem tax_bot : A.tax L h ⊥ = 0 := by rw [tax, price_bot, price_bot, sub_self]

variable {A L h}

theorem Funded.receipt_nonneg (ha : A.Funded) (hl : L ≤ A.base) {X} (hx : A.Good X) :
    0 ≤ A.receipt L h X := by
  rw [receipt_eq, ← A.balance_eq]
  exact add_nonneg (ha.balance_nonneg hx)
    ((A.tax_bot L h).ge.trans (A.tax_mono L h hl A.good_bot hx bot_le))

theorem Funded.tally_receipt [FlagTheory.{1}]
    (ha : A.Funded) (hl : L ≤ A.base) {x y} {a b c d}
    (hx : SimpleOn A.stock x) (hy : SimpleOn A.stock y)
    (cx : InCap a b x) (cy : y ≤ anchor d)
    (hab : a ≤ b) (hcd : c ≤ d) :
    tally (A.receipt L h) (cadd x y) (b+c) (b+d) ≤
      tally A.balance x a b + tally (A.receipt L h) y c d := by
  rw [receipt_eq, balance_eq]
  exact ha.goodCost.tally_cadd_tax hx hy cx cy hab hcd (A.tax_mono L h hl)

end OAI.NumberTheory.ShaFiniteness.WC.Bundle
