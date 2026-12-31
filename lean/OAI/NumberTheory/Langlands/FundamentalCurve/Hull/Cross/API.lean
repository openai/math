module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Spec
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Outlet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Slice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Lens
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sample

/-!
# The local geometry supplied by theta coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross

open ED ED.Torsion ED.Code
open Mirror Spindle
open scoped Ac Space Matrix

open Down

variable [Division] [TorsionData] [Phases]

variable {G D : Ac.{0}} [Abel G] [Space G] [Abel D] [Space D]
    {J : Type} {S : Atelier G J} {n : Type} [Fintype n] {A : Diagram n G}
    {g : AF G D} {Y : D} {U : Sb Y}

/-- Coloring action derived from the scalar structure. -/
def ink (G : Ac.{0}) [Space G] : Pigment G :=
  fun a X => Space.scalar X a

/-- Local post geometry on any slice seeing the given piece. -/
structure Seal (F : Cloth S A) (x : Lens g (A 0) Y) (b : Bundle n U.obj) : Prop where
  linear : Linear g
  tints : S.Tints (ink G)
  openSeal {K} (k : Invariant A K) (y : Lens g (k.slice 0) U.obj)
      (hy : y.send x (k.inc 0) = U.incl) :
    ∃ r, CopiesThrough b.T g y.i.hom r b.scanner ∧
      ∀ {L}, Full L →
        GeoPost L b.T (Space.scalar _) r
          (outlet (F.slice k) (fun W => W.pull (mp L)) ((F.slice k).m 0))

/-- Verification hypotheses: exact linear viewing, ratios realizing
the local piece, gauge restrictions with integral lifts at ambient level. -/
structure Fits (F : Cloth S A) (x : Lens g (A 0) Y) (b : Bundle n U.obj) : Prop where
  valid : b.Valid
  exact : g.Exact
  faithful : g.Faithful
  linear : Linear g
  tints : S.Tints (ink G)
  sketch : Sketches (gallery (ink G)) A
  denominators {p : n → ℤ} (hp : p ≠ 0) : Denominators A (vp p)
  realize {p} (hp : p ≠ 0) (s) :
    U.incl ≫ₐ x.send x (ratio A (vp p) s 0) = b.F p s ≫ₐ U.incl
  gauge (a) : ∃ f, U.incl ≫ₐ x.send x f = b.V a ≫ₐ U.incl ∧
    S.Sound (F.m 0) (F.m 0) f

class GeoAPI : Prop where
  pre {G : Ac.{0}} [Abel G] [Measured G] [Space G] {X : G}
      {n : Type} [Fintype n] {b : Bundle n X} (h : b.Valid) (zero : b.T = 0)
      {L} (full : Full L) :
    GeoPre L (Space.scalar _) b.scanner
  mkSeal {G D : Ac.{0}} [Abel G] [Measured G] [Space G] [Abel D] [Space D]
      {J : Type} {S : Atelier G J} {n : Type} [Fintype n] {A : Diagram n G}
      {g : AF G D} {Y : D} {U : Sb Y}
      {F : Cloth S A} {x : Lens g (A 0) Y} {b : Bundle n U.obj} :
    Fits F x b → Seal F x b

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross
