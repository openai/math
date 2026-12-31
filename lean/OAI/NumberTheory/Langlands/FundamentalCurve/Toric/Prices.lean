module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ExtractSpec

/-!
# Prices at the return prime: intermediate interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open Amp OC

namespace Desk

variable (D : Desk)

def diagonal (a b e : ℝ) :=
  D.r.map (F := ⊥) (pair D.s a b) (pair D.s (a - e) (b - e))
    (brM D.s a b (a - e) (b - e) 1 e)

lemma diag_kernel (a b e) :
    (D.diagonal a b e).ker = brackets D.r a b 1 e := by
  unfold diagonal brackets
  rw [Nat.cast_one, one_mul]

/-- Low-price HN prefixes for bundles modified at p.
`f w t` is call value (in price units). -/
structure Prices where
  take (w : ℝ) (t : ℝ) : D.Cut w
  nonneg {w t : ℝ} : 0 < w → take w t ≠ ⊥ → 0 ≤ t
  start : take D.W (4 * eta * D.W) ≠ ⊥
  C : ℝ
  C_pos : 0 ≤ C
  cheap {w t : ℝ} : 0 < w → t ≤ beta * w → take w t ≠ ⊥ →
    D.Cheap w (take w t) ∧ (D.E w).Rational (take w t) ∧
      -(w * C * D.rk (take w t)) ≤ D.ht w (take w t)
  f (w : ℝ) (t : ℝ) : ℝ
  total {w : ℝ} : 0 < w → w ^ 2 / 2 - w * eta ≤ f w w
  zero {w : ℝ} : 0 < w → f w 0 ≤ 0
  conv {w : ℝ} : 0 < w → ∀ t s, f w t - f w s ≤ (t - s) * D.rk (take w t)
  /-- Diagonal shortening takes low-price inputs to lower-price output.
  If the right shorter width has no price ≤ v, this bounds the left
  output by the difference. -/
  cut {a b s t e u v : ℝ} : 1/8 ≤ e → e < a → e < b →
    s + t - (1 - 40 * eta) * e < u + v → take (b - e) v = ⊥ →
    (D.diagonal a b e).push ((take a s).tensor (take b t)) ≤ (take (a - e) u).tensor ⊤

end Desk

class PricesAPI : Prop where
  get (D : Desk) : Nonempty D.Prices

/-- If nonzero Y and U meeting a suitable endpoint packet, the diagonal image
of U × Y cannot vanish; indeed the output continues meeting that endpoint. -/
class LandingAPI : Prop where
  land (D : Desk) (Y : D.Cut D.W) (hy : Y ≠ ⊥) :
    ∃ P, ∀ {a w : ℝ}, 0 ≤ a → a + D.W < w →
      ∀ U : D.Cut w, U ⊓ (D.H w).pkt P a ≠ ⊥ →
      ∀ X : D.Cut (w - D.W / 8),
        (D.diagonal w D.W (D.W / 8)).push (U.tensor Y) ≤ X.tensor ⊤ →
        X ⊓ (D.H (w - D.W / 8)).pkt P a ≠ ⊥

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
