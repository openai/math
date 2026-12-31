module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Inlet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Mosaic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SiteBasic

/-!
# Reset covering
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith BS
open ArithmeticIntersections.Toric (DyadRoot)
open scoped Ac Reg

variable {R : Arith} [Compatible R] {H : Axes R} {k : ℕ} {J : Type} {X : Reg R}
open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp

lemma Inlet.reset_grid (u : Inlet H k) {A : ℝ} (ha : 0 < A) {n}
    {z : DyadRoot.grid n → DyadRoot.grid k} (hz : Function.Injective z) :
    Covers ⊤ (fun j => reset H A (z j) (A/2^n)) := by
  let := Fintype.ofFinite (DyadRoot.grid n)
  apply covers_top.mpr
  refine (u.law ha).fill _ _ (Toric.Site.ofDyad_injective.comp (Subtype.val_injective.comp hz))
    (fun _ => by positivity) ?_
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    DyadRoot.card_grid,nsmul_eq_mul]
  push_cast
  exact mul_div_cancel₀ _ (by positivity)

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
