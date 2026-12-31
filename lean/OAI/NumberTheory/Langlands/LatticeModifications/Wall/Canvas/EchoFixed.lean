module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canvas.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Unravel

/-!
# Unit invariance of echo

As in the smooth vacuum, the expression on a site is compatible with
changes by a unit marking.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canvas
open AG AG.Space _root_.CategoryTheory DG Lab MeasureTheory
variable {R : Roster} {D : Setting R}
    [ChowBM R.k] [Biv (Space R.k)] [MarkProper R.p R.k R.n R.E] [Good (pt R.k)] [ChowPointAPI R.k]
    [Orientation R.k] [FlatBasic R.k] [CycleAPI R.k]
    [PostmarkAPI R.p R.k R.n R.E] [J.Valid R.p R.k R.n R.σ]

lemma echo_fixed (C : Canvas D) (z) {j : R.J} (hj : j ∈ J.unit R.p R.k R.n R.σ) :
    (full D).rep j (C.echo z) = C.echo z := by
  change ((full D).rep j ∘ₗ C.echo) z = _
  suffices (full D).rep j ∘ₗ C.echo = C.echo by rw [this]
  apply MarkCH.inject_ext
  intro a x u
  rw [LinearMap.comp_apply]
  induction u using C.dense.induction_on with
  | hp =>
    exact isClosed_eq (((full D).use j).continuous.comp (C.continues_echo.continuous x))
      (C.continues_echo.continuous x)
  | ih v =>
    rw [C.continues_echo.inject, LinearMap.comp_apply]
    let y := MarkCH.echo D.wtRep (MarkCH.inject D.wtRep x v)
    change (full D).rep j ((full D).inc y) = (full D).inc y
    rw [rep_inc, show D.wtRep j y = y from MarkCH.echo_mem _ D.wtRep_lc _ _ hj]
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canvas

