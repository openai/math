module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamTame
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCharts
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCusp
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoBubble

/-!
# Geometry of the measuring family: interface

Paper 1, §§M.3–6. Starting from a smooth affine of the right kind
(`Farm`), we want a `TameFamily`, **and** the ability to take measuring
curves in the parameter space capturing prescribed monodromy.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

namespace TameFamily

variable {F : Farm} {T : Scheme.{0}} {Y : SFT T}

/-- A piece of the good-locus family pulled to a base scheme. -/
structure Slice (G : TameFamily F) {T : Scheme.{0}} (Y : SFT T) where
  g : C(T.pt ℂ, G.good)
  map : Y.X ⟶ G.S.X
  bij (t : T.pt ℂ) :
    Set.BijOn (fun x ↦ (⟨map.pt x, Subsingleton.elim ..⟩ : G.S.pt ratCx))
      {x | Y.π.pt x = t}
      {y | G.f y = g t}
  closed : IsClosedImmersion (prod.lift Y.π (map ≫ G.p.hom))
  smooth : Smooth Y.π
  dim (y : Y.X) : Y.π.rdim y = F.r
  snc : Y.π.SNC (fun i ↦ (F.D i).comap (map ≫ G.p.hom))

namespace Slice

variable {G : TameFamily F}

abbrev p (A : Slice G Y) : Y.X ⟶ F.X.X := A.map ≫ G.p.hom

abbrev D (A : Slice G Y) (i : Fin F.n) := (F.D i).comap A.p

structure IsCube (K : Cube (Fin F.n) ⥤ SFT T) (A : Slice G (K.obj Cube.empty)) : Prop where
  cartesian : Cube.IsCartesian K
  closed {a b} (f : a ⟶ b) : IsClosedImmersion (K.map f).hom
  range (i : Fin F.n) : Set.range (K.map (Cube.stop (.one i))).hom = (A.D i).support

end Slice

/-- A measuring curve in the parameter space. The slice compares
the ordinary locus with the good family. The witness, on the other
hand, compares the cusp with a naive degeneration; it need not know
anything about the map into the good family. -/
structure Curve (G : TameFamily F) where
  m : ℕ
  C : NcfLine (Cube (Fin F.n)) (Fin m) ℚ
  beacon : C.Beacon F.r
  witness : CuspWitness beacon C.d F.X
  slice : G.Slice (C.ordinary.obj Cube.empty)
  cube : slice.IsCube _

abbrev Curve.Fortified {G : TameFamily F} (B : G.Curve) (p : Nat.Primes) : Prop :=
  B.C.Fortified p B.beacon

/-- Measuring curves can capture loops, while supporting a marking
with the requisite integral geometry. -/
def HasCurves (G : TameFamily F) : Prop :=
  ∀ (p : Nat.Primes) {x : G.good} {n : ℕ} (γ : Fin n → Curves.πpath x x),
    ∃ B : G.Curve, B.Fortified p ∧ Captures B.slice.g γ

end TameFamily

/-- Auxiliary existence theorem for the measuring geometry. -/
class TameGeometry : Prop where
  exists_family (F : Farm) : ∃ G : TameFamily F, G.HasCurves

end OAI.NumberTheory.Transcendence.MumfordTate.M
