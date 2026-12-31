module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.ForwardDefs
import Mathlib.Tactic.LinearCombination

/-!
# Single tariff setting

The payment envelope at any rate ≥ 1 is a monotone submodular
function bounding rank. Also consider the invoice (via *symmetric*
rank error).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Tariff

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- A tariff with basic properties of price = rank + scaled height.
Admissibility will be rationality of the cut. -/
structure Regular (c : Tariff L) : Prop where
  top : c.adm ⊤
  price_top : c.price ⊤ = rk (⊤ : L)
  sup {x y} : c.adm x → c.adm y → c.adm (x ⊔ y)
  inf {x y} : c.adm x → c.adm y → c.adm (x ⊓ y)
  rk_le {x} : c.adm x → rk x ≤ c.price x
  submod {x y} : c.adm x → c.adm y →
    c.price (x ⊔ y) + c.price (x ⊓ y) ≤ c.price x + c.price y

def invoice (c : Tariff L) (t : ℝ) (x : L) : ℝ :=
  ⨅ y : {y // c.adm y}, c.price y + t * rdist x y

namespace Regular

variable {c : Tariff L} (hc : c.Regular)
include hc

variable {t u r : ℝ} {x y : L}

theorem le_pay (h : ∀ y, c.adm y → r ≤ c.price y + t * gap x y) :
    r ≤ c.pay t x := by
  have : Nonempty {y // c.adm y} := ⟨⟨_, hc.top⟩⟩
  exact le_ciInf fun y => h y y.property

theorem le_add_pay {a : ℝ}
    (h : ∀ y, c.adm y → r ≤ a + (c.price y + t * gap x y)) :
    r ≤ a + c.pay t x :=
  sub_le_iff_le_add'.mp (hc.le_pay fun y hy => sub_le_iff_le_add'.mpr (h y hy))

theorem le_invoice (h : ∀ y, c.adm y → r ≤ c.price y + t * rdist x y) :
    r ≤ c.invoice t x := by
  have : Nonempty {y // c.adm y} := ⟨⟨_, hc.top⟩⟩
  exact le_ciInf fun y => h y y.property

theorem le_add_invoice {a : ℝ}
    (h : ∀ y, c.adm y → r ≤ a + (c.price y + t * rdist x y)) :
    r ≤ a + c.invoice t x :=
  sub_le_iff_le_add'.mp (hc.le_invoice fun y hy => sub_le_iff_le_add'.mpr (h y hy))

theorem pay_le (ht : 0 ≤ t) (x : L) (hy : c.adm y) :
    c.pay t x ≤ c.price y + t * gap x y := by
  refine ciInf_le ?_ (⟨y, hy⟩ : {y // c.adm y})
  refine ⟨rk (⊥ : L), ?_⟩
  rintro _ ⟨z, rfl⟩
  exact le_add_of_le_of_nonneg ((rk_mono bot_le).trans (hc.rk_le z.property))
    (mul_nonneg ht (gap_nonneg x z))

theorem invoice_le (ht : 0 ≤ t) (x : L) (hy : c.adm y) :
    c.invoice t x ≤ c.price y + t * rdist x y := by
  refine ciInf_le ?_ (⟨y, hy⟩ : {y // c.adm y})
  refine ⟨rk (⊥ : L), ?_⟩
  rintro _ ⟨z, rfl⟩
  exact le_add_of_le_of_nonneg ((rk_mono bot_le).trans (hc.rk_le z.property))
    (mul_nonneg ht (rdist_nonneg x z))

theorem pay_le_top (ht : 0 ≤ t) (x : L) :
    c.pay t x ≤ rk (⊤ : L) := by
  simpa only [hc.price_top, gap_eq_zero.mpr le_top, mul_zero, add_zero]
    using hc.pay_le ht x hc.top

theorem pay_le_invoice (ht : 0 ≤ t) (x : L) :
    c.pay t x ≤ c.invoice t x :=
  hc.le_invoice fun y hy => (hc.pay_le ht x hy).trans <|
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (gap_le_rdist x y) ht)

theorem rk_le_pay (ht : 1 ≤ t) (x : L) : rk x ≤ c.pay t x := by
  refine hc.le_pay fun y hy => ?_
  calc
    _ = rk (x ⊓ y) + 1 * gap x y := by rw [one_mul, gap]; abel
    _ ≤ _ := add_le_add ((rk_mono inf_le_right).trans (hc.rk_le hy))
      (mul_le_mul_of_nonneg_right ht (gap_nonneg ..))

theorem pay_mono (ht : 0 ≤ t) (htu : t ≤ u) (hxy : x ≤ y) :
    c.pay t x ≤ c.pay u y :=
  hc.le_pay fun z hz => (hc.pay_le ht x hz).trans <|
    add_le_add le_rfl <| mul_le_mul htu (gap_mono_left hxy z)
      (gap_nonneg ..) (ht.trans htu)

theorem invoice_mono (ht : 0 ≤ t) (htu : t ≤ u) (x : L) :
    c.invoice t x ≤ c.invoice u x :=
  hc.le_invoice fun _ hz => (hc.invoice_le ht x hz).trans <|
    add_le_add le_rfl (mul_le_mul_of_nonneg_right htu (rdist_nonneg ..))

theorem pay_gap (ht : 0 ≤ t) (x y : L) :
    c.pay t x ≤ t * gap x y + c.pay t y := by
  refine hc.le_add_pay fun z hz => ?_
  linear_combination hc.pay_le ht x hz +
    mul_le_mul_of_nonneg_left (gap_triangle x y z) ht

theorem pay_sup_add_pay_inf (ht : 0 ≤ t) (x y : L) :
    c.pay t (x ⊔ y) + c.pay t (x ⊓ y) ≤ c.pay t x + c.pay t y := by
  refine hc.le_add_pay fun v hv => ?_
  rw [add_comm (c.pay t x)]
  refine hc.le_add_pay fun u hu => ?_
  linear_combination
    hc.pay_le ht (x ⊔ y) (hc.sup hu hv) + hc.pay_le ht (x ⊓ y) (hc.inf hu hv) +
    hc.submod hu hv + mul_le_mul_of_nonneg_left (gap_sup_add_gap_inf x y u v) ht

end Regular
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Tariff
