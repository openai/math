module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FarAPI

/-!
# Far witness, deep version

This case allows grids far finer than exp(T) can afford.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands ArithmeticGeometry.Langlands
open Logic.Langlands.Pulse Real

section
variable [Scope] {M : Mission}

structure Midnight (L : ∀ [Tick], Stage M)
    (H T S prec cost amp : ∀ [Tick], ℝ)
    (W : ∀ [Tick], Pack.Box ℝ) : Prop
    extends Distant L (exp (3*H)) T S prec cost amp W where
  deep : ∃ K : ℕ, Often (L.DeepKit K H)
  height : glim S ≤ glim H
  heightErr : Negligible (glim T).exp (glim (amp^2 * H))
  boxErr : Negligible (glim T).exp (glim (amp^2 * W.err))
  roomLower : glim H ≺ₙ glim prec
  roomUpper : glim prec ≺ₙ (glim H).exp

end

class DeepFarAPI : Prop where
  deep [Scope] {M : Mission} {L : ∀ [Tick], Stage M}
    {H T S prec cost amp : ∀ [Tick], ℝ} {W : ∀ [Tick], Pack.Box ℝ}
    (h : Midnight L H T S prec cost amp W) :
    ∃ (n : ∀ [Tick], ℕ) (_ : ∀ [Tick], NeZero n),
      Often (prec ≤ log n ∧ log n ≤ prec + 1) ∧
      ∀ {V A : ∀ [Tick], Alphabet} {u : ∀ [Tick], V → ℝ} {a b : ℝ},
        Stake M amp W u a b →
        Often (log (Nat.card V) ≤ prec ∧ ∀ v, |u v| ≤ 1) →
        ∀ p : ∀ [Tick], Port (V.prod (torus M.r n)) A,
          Deposit L T amp p u a b

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
