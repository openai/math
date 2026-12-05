module

public import OAI.Yamabe.Surgery.ToricCorner.PitchScale
public import OAI.Yamabe.Surgery.BlockPoint.BasicInstances
public import OAI.Yamabe.Manifolds.Riemannian.Metric
public import OAI.Yamabe.Manifolds.TorusCharts

namespace OAI

/-!
# Rectangular witnesses for high-torsion ramps

As the calibration clamp threshold `D` varies, high-torsion points have
to be either *bright* enough to use a Sobolev inequality, or *dark* enough
that the entire set has small volume compared to the current threshold.
This file gives a predicate on surviving points in the block construction:
such a point comes with sector coordinates and a rectangular witness
with controlled metric.

This predicate can be preserved by geometry modifications away from
`safeBlock`. In particular this is designed for ramps to be out of the
way of the arc twist.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Surgery

open Set
open Yamabe.Manifolds
open scoped Yamabe.NormedInstances
open ToricCorner (thin)

/-- Safe from arc modifications, defined blockwise. -/
def safeBlock (S R : ℝ) : Set BlockPoint :=
  {z | let p := if z.block then z.coordinates.swap else z.coordinates
       p.1 ∈ Pants.band 0 ∨ p.2 ∉ Pants.band 0 ∨
       Pants.depth 0 p.2 ≤ thin R (0.55 * S)}

namespace SectorEstimates

/-- Sector coordinates. The side bit tells whether to swap coordinates. -/
def plot (i : Sector × Bool) (p : CornerCoord) : BlockPoint :=
  BlockPoint.sectorMap i.1 (if i.2 then p.swap else p)

/-- Rectangle of width `2 * w` about the transverse momentum `y`
(normalized small/large aspect is allowed). -/
def box (w y : ℝ) : Set CornerCoord :=
  {p | p.1.1 ∈ Icc 0 (2*w) ∧ p.2.1 ∈ Icc (y/2) (2*y)}

/-- Axis costs, with squared momentum widths as weights. -/
structure Costs (C w y : ℝ) (h : Gram (TangentFiber CornerCoord)) : Prop where
  pinchedCollar :
    h ((1,0),(0,0)) ((1,0),(0,0)) * w^2 ≤ C
  angle :
    h ((0,1),(0,0)) ((0,1),(0,0)) ≤ C
  trans :
    h ((0,0),(1,0)) ((0,0),(1,0)) * y^2 ≤ C
  angle' :
    h ((0,0),(0,1)) ((0,0),(0,1)) ≤ C

lemma Costs.mono {C C' w y : ℝ} {h}
    (hcost : Costs C w y h) (hle : C ≤ C') : Costs C' w y h :=
  ⟨hcost.pinchedCollar.trans hle, hcost.angle.trans hle, hcost.trans.trans hle, hcost.angle'.trans hle⟩

/-- Certifies the rectangle with specified width and transverse position. The
volume-scale dichotomy does not use `S` except as a limit on depth. -/
structure Size (S R D w y : ℝ) : Prop where
  width_pos : 0 < w
  width_small : w ≤ thin R 0.9
  trans_lower : thin R S ≤ y
  trans_upper : y ≤ thin R 0.9
  bright_or_dark :
    (thin R (D - 0.000005) ≤ w*y ∧ 1.99 < D) ∨
    (w*y ≤ thin R (D + 0.000005) ∧ D < 2*S)

/-- A safe ramp rectangle with controlled metric. -/
structure Witness (C S R D : ℝ) (g : Riemannian BlockPoint)
    (i : Sector × Bool) (w y : ℝ) : Prop extends Size S R D w y where
  safe : ∀ p ∈ box w y, plot i p ∈ safeBlock S R ∩ BlockPoint.core
  cost : ∀ p ∈ box w y, Costs C w y (Riemannian.pull (plot i) g p)

lemma Witness.mono {C C' S R D : ℝ} {g i w y}
    (h : Witness C S R D g i w y) (hle : C ≤ C') : Witness C' S R D g i w y :=
  ⟨h.toSize, h.safe, fun p hp ↦ (h.cost p hp).mono hle⟩

end SectorEstimates

/-- This block point is accounted for with a ramp rectangle. -/
def SectorBounds (C S R D : ℝ) (g : Riemannian BlockPoint) (z : BlockPoint) : Prop :=
  ∃ i w p, SectorEstimates.plot i p = z ∧ p.1.1 ∈ Icc 0 w ∧ SectorEstimates.Witness C S R D g i w p.2.1

variable {C S R D : ℝ} {g g' : Riemannian BlockPoint} {z : BlockPoint}

lemma SectorBounds.mono {C' : ℝ} (h : SectorBounds C S R D g z) (hle : C ≤ C') :
    SectorBounds C' S R D g z := by
  obtain ⟨i,w,p,he,hp,h⟩ := h
  exact ⟨i,w,p,he,hp,h.mono hle⟩

lemma SectorBounds.congr (h : SectorBounds C S R D g z)
    (he : ∀ z ∈ safeBlock S R ∩ BlockPoint.core, g z = g' z) :
    SectorBounds C S R D g' z := by
  obtain ⟨i,w,p,hz,hp,h⟩ := h
  refine ⟨i,w,p,hz,hp,h.toSize,h.safe,?_⟩
  intro q hq
  unfold Riemannian.pull Riemannian.pullWithin
  rw [← he _ (h.safe q hq)]
  exact h.cost q hq

end Yamabe.Surgery

end

end

end OAI
