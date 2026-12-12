module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Ncf
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.API
public import OAI.NumberTheory.Transcendence.Eff.PrimesDefs

/-! # Specifications: search for measuring lines and fortification

Additional API for §M.
In addition to the tasks in `Ncf`, use `diagramData` for diagrams
obtained by base change (such as `C.affine`), and `getE` for base change
arrows between them.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Polynomial

namespace OAI.NumberTheory.Transcendence.Effective

open MumfordTate.M

instance {J ι R : Type} [SmallCategory J] [Fintype ι] [CommRing R] [IsNoetherianRing R]
    (C : NcfLine J ι R) : Nonempty (NcfFrame C) :=
  ⟨{ curve := Classical.ofNonempty, total := fun _ => Classical.ofNonempty }⟩

scoped macro "ENCF " J:term:max ppSpace ι:term:max ppSpace R:term:max ppSpace C:ident
    ", " t:term : term =>
  `(ALL ($C:ident : NcfLine $J $ι $R) [NcfFrame $C], ncfData $C ⟶ₑ $t)

local macro "LINE " R:ident ppSpace L:ident ", " t:term : term =>
  `(ALL ($L:ident : LineGeometry $R) [AGFrame (LineGeometry.curve $L)],
      lineGeometryData $L ⟶ₑ $t)

local macro "IDX " ι:ident ", " t:term : term =>
  `(ALL ($ι:ident : Type) [Fintype $ι] [ERep $ι], finData $ι ⟶ₑ $t)

namespace NcfEff

local macro "CTX " J:ident ppSpace ι:ident ppSpace R:ident ", " t:term : term =>
  `(ALL ($J:ident : Type) [SmallCategory $J] [ERep $J] [∀ i j : $J, ERep (i ⟶ j)]
        ($ι:ident : Type) [Fintype $ι] [ERep $ι]
        ($R:ident : Type) [CommRing $R] [ERep $R], $t)

@[effect] lemma mk : Can (CTX J ι R, ENCF J ι R C, getE (DNcfLine.mk C)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ h
  eff_apply h

@[effect] lemma obj : Can (CTX J ι R, INPUT C : DNcfLine J ι R, ncfData C.obj) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ (C, h)
  eff_apply h

@[effect] lemma chart : Can (ALL (R : Type) [CommRing R] [ERep R]
    (L : LineGeometry R) [AGFrame L.curve],
    INPUT c : MeasuringChart L.s L.D, getE c.d ∧ₑ getE (L.chartHom c)) := by
  eff_intro _ _ _ _ _ (c, h)
  eff_apply h

@[effect] lemma line : Can (ALL (k : Type) [Field k] [ERep k], LINE k L, getE L.line) := by
  unfold LineGeometry.line LineGeometry.d
  eff

@[effect] lemma openFace : Can (ERING R, ALL (α : Type) (F : Cube α ⥤ SchFT R[X])
    [AGFrame (F.obj Cube.empty)] (r : ℕ), INPUT b : Beacon F r, getE b.openFace) := by
  eff_intro _ _ _ _ _ _ _ _ _ (b, h)
  eff_apply h

end NcfEff

class NcfAPI : Prop where
  -- Search for measuring lines
  lines : Can (ERING R, ECAT J, IDX ι, enumerate (DNcfLine J ι R))
  charts : Can (ERING R, LINE R L,
    enumerate (MeasuringChart L.s L.D) ∧ₑ semiEqE (MeasuringChart L.s L.D))

  -- Charts, places and fibers
  inc : Can (ERING R, LINE R L, INPUT c : MeasuringChart L.s L.D,
    fullMapData (base (Sp R[X])) L.curve c.inc ∧ₑ fullMapData (A1 R) L.curve c.inc)
  place : Can (ERING R A, LINE R L, INPUT (c : MeasuringChart L.s L.D) (f : R →+* A) (x : A),
    fullMapData (base (Sp A)) L.curve (c.place f x))
  ord : Can (EFIELD k, LINE k L, fullMapData (base (Sp L.line.R)) L.curve L.ord)

  bc : Can (ERING R A, ECAT J, IDX ι, ENCF J ι R C, ALL u : Sp A ⟶ C.S,
    fullMapData (base (Sp A)) C.curve u ⟶ₑ
      (diagramData (baseChangeDiag C.F u) ∧ₑ
       INPUT j, fullMapData ((baseChangeDiag C.F u).obj j) (C.total.obj j)
         ((cartNat C.F u).app j).hom))

  factor : Can (ERING R A B, ECAT J, IDX ι, ENCF J ι R C,
    ALL (u : Sp A ⟶ C.S) (v : Sp B ⟶ C.S),
      fullMapData (base (Sp A)) C.curve u ⟶ₑ fullMapData (base (Sp B)) C.curve v ⟶ₑ
        INPUT w, ALL h, getE ((cartNat C.F u).factor (cartNat C.F v) w h))

  chartV : Can (ERING R, ECAT J, IDX ι, ENCF J ι R C,
    INPUT (c : MeasuringChart C.s C.D) (j : J) (i : ι), getE (C.chartV c j i))

  -- Beacon and fortification
  zero : Can (ERING R, ESCH (Polynomial R) X, setData X (zeroFiber X))
  beacons : Can (ERING R, EFIN α, EDIAG (Cube α) (Polynomial R) F,
    INPUT r, enumerate (Beacon F r) ∧ₑ semiEqE (Beacon F r))
  face : Can (ERING R, EFIN α, EDIAG (Cube α) (Polynomial R) F,
    INPUT (r : ℕ) (b : Beacon F r) (i : Fin (r+2)), setData (F.obj Cube.empty) (b.face i))
  fortified : Can (EFIN α, IDX ι, ENCF (Cube α) ι ℚ C,
    INPUT (p : Nat.Primes) (r : ℕ) (b : C.Beacon r), semi (C.Fortified p b))

namespace NcfAPI
attribute [effect] lines charts inc place ord bc factor chartV zero beacons face fortified
end NcfAPI

end OAI.NumberTheory.Transcendence.Effective
