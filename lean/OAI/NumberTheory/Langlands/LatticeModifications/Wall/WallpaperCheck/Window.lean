module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScan

/-!
# Screening a special fiber

* `extend` and `recover`: Layer is essentially just its special-fiber
  reed with the residual action.
* Given the prescription of plaque pickups on the reed
  (`Scan`), `attain` restricts to an actual
  **open** that gives a screen. At every inspector over alg closed field,
  its whole fiber is picked by the actual labels (`all`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory

structure WallpaperCheck {R : Roster} (S : Shape R) : Prop where
  /-- Extend special-fiber datum to a layer with identification. -/
  extend (r : Reed S) (hr : r.Valid) :
    ∃ O : Layer S, O.Valid ∧ O.level = r.level ∧
      ∃ m : O.reed.Map r, IsIso m.f
  /-- Recovery through canonical layer extension. -/
  recover (O : Layer S) (ho : O.Valid) :
    O.reed.Valid ∧ IsIso ((Reed.Map.refl O.reed).total 1).map
  /-- Attained part of any prescribed pickups extends to an actual screen. -/
  attain {D : Setting R} (r : Reed S) (hr : r.Valid) (p : Scan D r) :
    ∃ X : Screen D S, X.Valid ∧ X.level = r.level ∧
      ∃ m : X.toLayer.reed.Map r, OpenImm m.f ∧ m.Reads X.reading.scan p
  /-- Every point has at least one raw lift with inspector. -/
  through {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K]
      (l : ℕ) (y : S.atlas l (CommAlgCat.of R.k K)) :
    ∃ x : Inspector S (CommAlgCat.of R.k K), (S.forget le_top).app x.x = y
  /-- Surjectivity with actual labels. -/
  all {D : Setting R} (X : Screen D S)
      {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K]
      [PerfectRing (CommAlgCat.of R.k K) R.p]
      (x : Inspector S (CommAlgCat.of R.k K))
      (y : X.sp (CommAlgCat.of R.k K))
      (e : X.spBase.app y = (S.forget le_top).app x.x) :
    ∃ d, X.reading.pick x (D.plaques.diagram d) = y
  /-- Any picked sheet, or indeed any special-fiber geometric point,
  lifts through a valid model. -/
  lands {O : Layer S} {T : Trait S} (M : Model O T) (hv : M.Valid)
      (K : Type) [Field K] [Algebra R.k K] [IsAlgClosed K] :
    Function.Surjective (M.special.map.app (A := CommAlgCat.of R.k K))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
