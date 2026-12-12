module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameRule
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.LandsIn
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Coords

/-!
# Naturality of realization systems

`R.Natural` asks that pullback (allowing change of field), shift and
cross product be morphisms of systems in coordinates.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence
open Groups

namespace Cell.Along

variable {k l : Type} [Field k] [Field l] {u : k →+* l} {s : k →+* ℂ} {t : l →+* ℂ}
  {X : Cell (SchFT k)} {Y : Cell (SchFT l)} {i : ℤ}
  {m n : Type} [DecidableEq m] [Fintype m] [Fintype n]

abbrev pullMat (f : Along Y X (Sp.map u)) (h : t.comp u = s)
    (a : X.BBasis s i m) (b : Y.BBasis t i n) :=
  LinearMap.toMatrixOver (algebraMap ℚ ℂ) a b (f.pullB ℚ i (Geo.hol_pt_comp h))

lemma pullMat_vert (s : k →+* ℂ) {Y : Cell (SchFT k)} (f : Y ⟶ X)
    (a : X.BBasis s i m) (b : Y.BBasis s i n) :
    ((vert f).cast Sp.map_id.symm).pullMat (RingHom.comp_id _) a b =
      Cell.pullMat s f a b := by
  rw [Cell.pullMat, pullMat, pullB_cast _ _ (Scheme.pt.pt_id (Sp.pt s)), pullB_vert]

end Cell.Along

namespace MumfordTate.FrameRule
open Cell

variable {K : IntermediateField ℚ ℂ} {I : Type*}

/-- Pullback, shift and cross product give morphisms of systems. -/
structure Natural (R : FrameRule K I) : Prop where
  along {k l : Type} [Field k] [Field l] {u : k →+* l} {s : k →+* ℂ} {t : l →+* ℂ}
    {X : Cell (SchFT k)} {Y : Cell (SchFT l)} {i : ℤ}
    {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    (ht : LandsIn t K) (f : Along Y X (Sp.map u)) (h : t.comp u = s)
    (a : X.Frames s i m) (b : Y.Frames t i n) :
    (R.obj a).IsHom (R.obj b) (f.pullMat h a.b b.b)
  shift {k : Type} [Field k] {s : k →+* ℂ} {X : Cell (SchFT k)} {i j d : ℤ}
    {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    (hs : LandsIn s K) (h : d + j = i)
    (a : (X.shift d).Frames s i m) (b : X.Frames s j n) :
    (R.obj a).IsHom (R.obj b) (shiftMat s h a.b b.b)
  cross {k : Type} [Field k] {s : k →+* ℂ} {X Y : Cell (SchFT k)} {i j d : ℤ}
    {m n r : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    [DecidableEq r] [Fintype r]
    (hs : LandsIn s K) (h : i + j = d)
    (a : X.Frames s i m) (b : Y.Frames s j n) (c : (X ⊗ Y).Frames s d r) :
    ((R.obj a).tens (R.obj b)).IsHom (R.obj c) (crossMat s h a.b b.b c.b)

variable {R : FrameRule K I} {k : Type} [Field k] {s : k →+* ℂ}
  {X Y : Cell (SchFT k)} {i : ℤ}
  {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

lemma Natural.pull (hR : R.Natural) (hs : LandsIn s K) (f : Y ⟶ X)
    (a : X.Frames s i m) (b : Y.Frames s i n) :
    (R.obj a).IsHom (R.obj b) (pullMat s f a.b b.b) := by
  rw [← Along.pullMat_vert]
  exact hR.along hs ..

lemma Natural.change (hR : R.Natural) (hs : LandsIn s K)
    (a : X.Frames s i m) (b : X.Frames s i n) :
    (R.obj a).IsHom (R.obj b) ((b.b.toMatrix a.b).map (algebraMap ℚ ℂ)) := by
  have e := hR.pull hs (𝟙 X) a b
  rw [pullMat, LinearMap.toMatrixOver, LinearMap.toMatrix_eq_basisToMatrix,
    pullB, pullS_id] at e
  exact e

end MumfordTate.FrameRule
end OAI.NumberTheory.Transcendence
