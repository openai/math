module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Daylight
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Refinement
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Common

/-!
# Summary statement

Core conclusions. For price comparison see Payment and Exchange.
-/

public section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve Tower Vertical

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]

structure Platform : Prop where
  /-- Context (including existence of the good families,
  and providing parameters for dictionary markers). -/
  surface : SurfaceTheorem T
  product : T.ProductLaws
  horizontal (L : T.Level) : (H L).Good false
  morning (L : T.Level) : Morning L
  /-- Conclusions on refinement, unary access and common categories. -/
  scene (D : Family T) : D.Good → Refinement D ∧ Access D ∧ Common D
  /-- The generic wire model. -/
  mosaic (n : ℕ) : Nonempty (Mosaic T n)
  /-- Existence of Daylight — a faithful generic realization with the
  compatibilities, strictness and ranks as in the manuscript. We also
  specify the characterization used in our proof via tracking along
  separating poses. -/
  day {n : ℕ} (hn : 0 < n) (D : Family T) (d : D.Good)
      (L : T.Level) (M : Mosaic T n) :
    Nonempty (Fan.Chart T n) ∧
      ∀ C : Fan.Chart T n, ∃ r : Daylight D L M, ∀ ⦃X Y : B.R.N⦄ t (f : M.S.A X Y),
        r.sky t f ↔ Born L t ∧ Runs M C L t f
  /-- Consistency across choices. -/
  independent {n : ℕ} {L : T.Level} {X Y : B.R.N} {M M' : Mosaic T n}
      {C C' : Fan.Chart T n} {t} {f : M.S.A X Y} {f' : M'.S.A X Y} :
    Born L t → Runs M C L t f → Runs M' C' L t f' → M.graph f = M'.graph f'

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
