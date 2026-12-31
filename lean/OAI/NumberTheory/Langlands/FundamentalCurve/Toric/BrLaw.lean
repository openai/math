module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Return

/-!
# Bracket interface for toric return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open ArithmeticIntersections.Toric
open scoped Ac

namespace Tri

variable {C : Ac} [Abel C] [Tensor C] {X Y Z : C}

def vu (Z : C) (u : Sb (X ⊗ₒ Y)) : Sb (X ⊗ₒ (Y ⊗ₒ Z)) :=
  (tAssoc _ _ _).inv.pull (u.tensor ⊤)

def vh (Y : C) (u : Sb (X ⊗ₒ Z)) : Sb (X ⊗ₒ (Y ⊗ₒ Z)) :=
  (aid X ⊗ₐ (tBraid Y Z).hom).pull (vu Y u)

end Tri

structure BrLaw {B : Base} (H : Axes B.R) (D : BrPkt H) : Prop where
  rational (a b q) {e : ℝ} : 0 ≤ e →
    ((H a).E.tensor (H b).E).Rational (D a b q e)
  rank (a b q) {e : ℝ} : 0 ≤ e →
    B.R.rank (D a b q e).obj = max a 0 * max b 0 - max (a - e) 0 * max (b - q * e) 0
  rectangle (a b P) {t u e : ℝ} : 0 ≤ t → 0 ≤ u → t + u ≤ e →
    ((H a).pkt P t).tensor ((H b).pkt P u) ≤ D a b 1 e

  slab (a b : ℝ) (p : Nat.Primes) (dur : ℝ) {e t : ℝ} : 0 ≤ dur →
    0 ≤ e → 0 ≤ t → e + t < b →
    let s := sp (B.prime p) dur ((H a).E.tensor (H b).E)
    s (D a b 1 e) ⊓ s (.tensor ⊤ ((H b).pkt idSite t)) ≤
      s (.tensor ((H a).pkt idSite (e + t)) ⊤)
  frob (a b : ℝ) (q : Nat.Primes) (ζ : DyadRoot) {ρ t u e : ℝ} :
    0 ≤ ρ → 0 ≤ t → 0 ≤ u → t + (u + ρ) ≤ e →
    let s := sp (B.prime q) (ρ * Real.log q.val) ((H a).E.tensor (H b).E)
    s (.tensor ((H a).pkt (.ofDyad (ζ ^ q.val)) t)
      ((H b).pkt (.ofDyad ζ) (q.val * u))) ≤ s (D a b q.val e)
  bridge (a b c : ℝ) (q : ℕ) (p : Nat.Primes) (dur : ℝ) {d e t : ℝ} :
    0 ≤ dur → 0 ≤ d → 0 ≤ e → d + e ≤ t → t < a →
    let s := sp (B.prime p) dur ((H a).E.tensor ((H b).E.tensor (H c).E))
    s (Tri.vu _ (D a b 1 d)) ⊓ s (Tri.vh _ (D a c q e)) ≤
      s (.tensor ⊤ (D b c q t))

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
