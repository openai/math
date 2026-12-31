module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Seeing

/-!
# Sharp positive grids in Era

Availability of fitting booths for every origin, real center-height,
beamlet stencil displaying a price, and mesh satisfying aspect ratios
controlled by the pencil dimension. Here the plate starts at ruler zero
(so aim the beamlet origin at the desired width shift).

This abstract interface covers use of matching booth activation on any
such chamber and format; it does not *characterize* sharpness of a grid,
nor carry the additional phase and mass estimates of a positive
grid. See sibling dossier of a specific solution of `Facets` with
these controls.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT DG Probe _root_.CategoryTheory

/-- Aspect of interval and step relative to center and height. -/
structure SharpGrid (K : ℝ) (x : ℚ) (s : ℚ) (n : ℕ) (z : ℂ) : Prop where
  step : 0 < s
  left : K * z.im ≤ -z.re - x
  right : K * z.im ≤ x + (n : ℝ) * s + z.re
  high : K * s ≤ z.im

/-- The same format works for every lens on every width choice,
given dimension and step count. -/
structure Facets (d : ℕ) (K : ℝ) (b : ℕ → Budget) : Prop where
  pos : 0 < K
  sizes {x s n z} : SharpGrid K x s n z → d ≤ n
  fits [Serre.Available.{0}] [Db.Law] [CanvasLaw]
    {I : Type} {U : UFrame I} {f : Starlight} {F : Face} {m : f.records I}
    {O : Objective (f.years I) U F m} {g : Focus O} {a : O.Scope}
    (v : Perspective g) (t : Beamlet O d) (r : Lens g) {p : Plate d 0}
    (h : t.SafeOn a p) {P : Price O.C} {z} :
    p.budget = b p.top → SharpGrid K 0 p.step p.top z →
    P.Display (Probe.price (one d) g.price (pt z)) (g.screen t.pencil) →
    (t.band r h).Fits p.budget P
  ready {p : Plate d 0} {h : ℚ} :
    p.budget = b p.top → SharpGrid K 0 p.step p.top (Plate.z h) → p.Ready h
  projects [PricingAPI] {p : Plate d 0} {z : ℂ}
    (budget : p.budget = b p.top) (sharp : SharpGrid K 0 p.step p.top z)
    {D A : DGCat.{0}} [Stable D] [Stable A] {E : Ac.{0}} [Abel E] [Measured E]
    {P : { p : Price A.triCat // p.Complete }} {H : AF A.triCat.ac E}
    (zeroth : P.val.Zeroth H)
    {Q : Price D.triCat} {F : D.triCat ⥤ (cat ℚ (one d) A).triCat}
    (disp : Q.Display (price (one d) P (pt z)) F)
    {r : Raster p.panel D.triCat E} (agrees : r.Agrees (p.draw disp.exact H)) :
    (r.screen p.budget).Projects Q

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
