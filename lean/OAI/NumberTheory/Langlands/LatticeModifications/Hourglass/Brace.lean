module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Store

/-!
# Cell geometry certificates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Supply Vacuum Dust Easel Filter

/-- Suitable for the one-cell retained rank test. -/
structure Piece (S : Scheme) (d : Draft) (T : Tray) (R : ℝ)
    (A : Tokens) (z : Cell Badge) (x : Badge) : Prop where
  word : A ⊆ T.kit.tokens
  lit : Lit S A
  lower : 8 * mesh d.n ≤ A.width S.col
  upper : A.widthR S.col ≤ R
  fit : z.Fits T.badges
  stroke : S.Stroke z.A
  first : First T z.A x
  grains : z.G = S.dust d A
  lost : ((S.base d A) \ z.A).card ≤ 1
  extra : S.width (z.A \ S.base d A) ≤ mesh d.n

/-- Geometry for single insertion. -/
structure Link (S : Scheme) (T : Tray) (X Y : Badges) : Prop where
  left : (T.shelf S.face).Multi X
  right : (T.shelf S.face).Multi Y
  lag : (T.shelf S.face).Lags Y X
  balanced : Balanced Y

structure Fit (S : Scheme) (d : Draft) (T : Tray) (R : ℝ)
    (b : Belt) (β χ : Badge) (A M : Tokens) : Prop where
  width : Tokens.widthR (A ∪ M) = A.widthR
  start_piece : Piece S d T R (A ∪ M) (start S d A M) χ
  wide_piece : Piece S d T R (A ∪ M) (wide S d b A M) χ
  beaded_piece : ∀ j, Piece S d T R A (beaded S d b β A j) (b.bead j)
  single : Link S T (start S d A M).A (push b).A
  bank : (T.shelf S.face).Bank (wide S d b A M).A
    (fun j => (beaded S d b β A j).A) (fun j => (pull S d b β M j).A)
  balanced : ∀ j, Balanced (pull S d b β M j).A
  lag : ∀ j, T.slower (b.bead j) χ

class Bracing : Prop where
  fit {S d T R b β χ A M} : Scheme.Legible S d T → Case S d T R b β χ A M →
    Fit S d T R b β χ A M

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
