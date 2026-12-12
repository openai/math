module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.AdicTransport

/-!
# Maps and connecting at all levels

Statement of compatibility for actual cohomology maps (also connecting)
in the Betti and arithmetic systems, in the conventions of BettiLocalExactness;
at all prime power levels, also on the adic cohomology.
For families with good models, use with Beat's `CompatibleCohomology`,
which supplies `BettiStiff` and `LisseCohomology`.
`i+1=j` is the connecting convention, including for the relative sequence of
a pair.

Uses/adapts this project throughout, e.g., the earlier étale transport argument.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open Cell OAI.NumberTheory.Transcendence.IteratedPeriods IteratedPeriods.Etale Arch

/-- A choice of fiber square. -/
structure ShearRoutes {S : Scheme.{0}} {X Y : Cell (SFT S)} (f : X ⟶ Y) (x : S.GeomPt) where
  l : X.Leg x
  r : Y.Leg x
  g : l.cell ⟶ r.cell
  comm : l.arrow.Comm r.arrow g f

section
variable {S : Scheme.{0}} {X Y : Cell (SFT S)} {f : X ⟶ Y} {x : S.GeomPt}

namespace ShearRoutes

/-- Corresponding choice for the cone. -/
abbrev c (a : ShearRoutes f x) : (cone f).Leg x where
  cell := cone a.g
  arrow := Along.cone _ _ _ _ a.comm
  cart := a.l.cart.cone a.r.cart a.comm

abbrev pull (a : ShearRoutes f x) (p : ℕ) [Fact p.Prime] (i : ℤ) :=
  pullEtTowerX (SFT.forget _) p i a.g

abbrev δ (a : ShearRoutes f x) (p : ℕ) [Fact p.Prime] {i j : ℤ} (e : i+1=j) :=
  δEtTowerX (SFT.forget _) p a.g e

end ShearRoutes

/-- The maps agree via comparison. -/
structure Accord {x : S.pt ℂ} {p : ℕ} [Fact p.Prime] {i j : ℤ}
    (l : X.Leg (toGeomPt x)) (r : Y.Leg (toGeomPt x))
    (b : (R : Type) → [Ring R] → X.HB x R i →ₗ[R] Y.HB x R j)
    (t : (l.cell.etTower p i).Hom (r.cell.etTower p j)) : Prop where
  finite (n : ℕ) (v) :
    Y.relEB (ZMod (p^n)) j x (r.stalk _ _ (t.f n v)) =
      b _ (X.relEB (ZMod (p^n)) i x (l.stalk _ _ v))
  integral (v) :
    t.lim (etLiftZ p i l v) = etLiftZ p j r (b _ v)
  rational (v) :
    t.rat (l.arrow.etLift p i (pt_idC x) v) =
      r.arrow.etLift p j (pt_idC x) (b _ v)

end

/-- Functoriality: maps of Betti and arithmetic local systems, compatible. -/
class ConnectingMapLaws : Prop where
  pull_top {S : Scheme.{0}} {X Y : Cell (SFT S)} (f : X ⟶ Y) (R : Type) [Ring R]
      (i : ℤ) (hX : BettiStiff X) (hY : BettiStiff Y)
      {x y : S.pt ℂ} (q : Path.Homotopic.Quotient x y) (v) :
    hX.tr R i q (pullB x R i f v) = pullB y R i f (hY.tr R i q v)
  connecting_top {S : Scheme.{0}} {X Y : Cell (SFT S)} (f : X ⟶ Y) (R : Type) [Ring R]
      {i j : ℤ} (e : i+1=j) (hX : BettiStiff X) (hc : BettiStiff (cone f))
      {x y : S.pt ℂ} (q : Path.Homotopic.Quotient x y) (v) :
    hc.tr R j q (δB x R f e v) = δB y R f e (hX.tr R i q v)
  pull_ar {S : Scheme.{0}} {X Y : Cell (SFT S)} {f : X ⟶ Y} (p : ℕ) [Fact p.Prime]
      (i : ℤ) (hX : LisseCohomology X) (hY : LisseCohomology Y)
      {x y : S.GeomPt} (q : EtPath x y) (a : ShearRoutes f x) (b : ShearRoutes f y) :
    (hX.transportTower p i a.l b.l q).comp (a.pull p i) =
      (b.pull p i).comp (hY.transportTower p i a.r b.r q)
  connecting_ar {S : Scheme.{0}} {X Y : Cell (SFT S)} {f : X ⟶ Y} (p : ℕ) [Fact p.Prime]
      {i j : ℤ} (e : i+1=j) (hX : LisseCohomology X) (hc : LisseCohomology (cone f))
      {x y : S.GeomPt} (q : EtPath x y) (a : ShearRoutes f x) (b : ShearRoutes f y) :
    (hc.transportTower p j a.c b.c q).comp (a.δ p e) =
      (b.δ p e).comp (hX.transportTower p i a.l b.l q)
  pull_cmp {S : Scheme.{0}} {X Y : Cell (SFT S)} {f : X ⟶ Y} (p : ℕ) [Fact p.Prime]
      (i : ℤ) {x : S.pt ℂ} (a : ShearRoutes f (toGeomPt x)) :
    Accord a.r a.l (fun R _ => pullB x R i f) (a.pull p i)
  connecting_cmp {S : Scheme.{0}} {X Y : Cell (SFT S)} {f : X ⟶ Y} (p : ℕ) [Fact p.Prime]
      {i j : ℤ} (e : i+1=j) {x : S.pt ℂ} (a : ShearRoutes f (toGeomPt x)) :
    Accord a.l a.c (fun R _ => δB x R f e) (a.δ p e)

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
