module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Voucher

/-!
Full-ray funded bill.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {S : Script}
  {q : Film l K S}
variable [Serre.Available.{0}] {D : Depot K}
variable {R : Theme I} {x : Years K R} {V : UFrame J} {b : U.Branch (stage V)}

namespace Tariff

structure Coupon (a : q.Tariff D) (m : ℕ) (M : ℝ) (c F : Face) (t : Terrain l y) (w : ℝ) :
    Prop where
  honors : a.Honors c F t w
  charge : IsCharge (C := (q.terminal D c F t w).C.triCat) (a.fee c F t w)
  funds (n : ℝ) (hn : 0 < n) :
    (q.terminal D c F t w).Funds (n • (orth c).base) (M / n^m) (a.fee c F t w)

lemma Coupon.voucher {a : q.Tariff D} {m M c F} {t : Terrain l y} {w}
    (h : a.Coupon m M c F t w) : a.Voucher M c F t w where
  honors := h.honors
  charge := h.charge
  funds := by simpa using h.funds 1 zero_lt_one

end Tariff

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
