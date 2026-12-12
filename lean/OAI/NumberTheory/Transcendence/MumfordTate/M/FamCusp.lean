module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkBeacon
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
public import OAI.NumberTheory.Transcendence.Geo.Point.Rational
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-!
# The simplex boundary at the measuring cusp

Geometric input for nonvanishing in the measurement theorem
(Paper 1, §§M.5–6). The naive family has a cusp fiber which
is a finite pullback of the coordinate simplex boundary; we
compare the measuring family with the naive family. It will
not be necessary to ask for flatness or semistability.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

namespace Cusp

/-- Base-change an ambient `T` to the affine line. -/
abbrev Space (T : SchFT ℚ) : Scheme := T.X ⨯ Sp ℚ[X]

/-- Inclusion at zero. -/
def zero (T : SchFT ℚ) : T.X ⟶ Space T :=
  prod.lift (𝟙 _) (T.π ≫ Sp.map (evalRingHom 0))

abbrev map {Y : SchFT ℚ[X]} (T : SchFT ℚ) (p : Y.X ⟶ T.X) : Y.X ⟶ Space T :=
  prod.lift p Y.π

end Cusp

open Cusp

/-- The affine family is marked via `b` (`Beacon`).

* `H` is the section cutting out the naive extension of the
  family to the affine line.
* `p` presents the map to this extension, bijective on complex
  points in the ordinary locus.
* `T` is the ambient scheme. In the application we have additional
  hypotheses (projective, smooth of dimension r+1, etc.).
-/
structure CuspWitness
    {α : Type} {r : ℕ} {F : Cube α ⥤ SchFT ℚ[X]}
    (b : Beacon F r) (d : ℚ[X]) (T : SchFT ℚ) where
  p : (F.obj Cube.empty).X ⟶ T.X
  x : T.X ⟶ PSpace (Fin (r+2))
  finite : IsFinite (prod.lift T.π x)
  surj : Surjective (prod.lift T.π x)
  faces (i) : b.face i = {y | (p ≫ x) y ∉ PSpace.chart i}
  H : (Space T).Raw
  reg : ((prod.fst ≫ x).lineMap (PSpace.O1 _ ^ (r+2))).Reg H
  center : (zero T).rawMap H = x.rawMap (∏ i, PSpace.X i)
  image (y : (F.obj Cube.empty).X) : ¬IsUnit (H (map T p y))
  bij (t : (Sp ℚ[X]).pt ℂ) (ht : t.toRingHom d ≠ 0) :
    Set.BijOn (map T p).pt
      {y | (F.obj Cube.empty).π.pt y = t}
      {z | (prod.snd : Space T ⟶ _).pt z = t ∧ ¬IsUnit (H z.support)}

end OAI.NumberTheory.Transcendence.MumfordTate.M
