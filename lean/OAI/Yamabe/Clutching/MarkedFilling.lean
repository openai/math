module

public import OAI.Yamabe.Manifolds.Bundle.Combined
public import OAI.Yamabe.Manifolds.FramedBundle.Collar
public import OAI.Yamabe.TorusCap.NullHomotopy

namespace OAI

/-!
# Markings, sectors and filling

Bootstrap definitions for closing an exterior combined structure by a reference
cap, preserving sectors and charges. No quotient by isomorphism: instead we work
directly with representatives of sectors, witnesses to fillings, markings
actual bundle maps to the fixed trivial cap model.

Standing notation: `E` exterior; `D` cap; `X` filling; glued with seam `Y`.
Underlying oriented frame SO(4)-bundles `Q` are fixed and identifications
strict (`.rot = Q`). Over cap, *both* SO and combined Bundle literally trivial
(`= 1`). Even there the **tube** frames are nontrivial.
-/

@[expose] public section

noncomputable section
namespace Yamabe.Clutching.MarkedFillings

open Yamabe.Manifolds Yamabe.Monopole

variable {E D X Y : Type}

/-- Expression in cap coordinates of a closed bundle map, given identifications
`v` and `v'` of the restrictions to `D` with trivial model. -/
def capGauge (j : D → X) (v v' : D → SpinGaugeGroup) (h : X → SpinGaugeGroup) : D → SpinGaugeGroup :=
  fun d => v' d * h (j d) * (v d)⁻¹

variable [TopologicalSpace E] [Space E] [TopologicalSpace D] [Space D]
variable [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]

/-- Combined structure on the closed manifold. -/
structure ClosedBundle (Q : Bundle X SO4) (B : Bundle X SpinGaugeGroup) : Prop where
  regular_bundle : B.Regular ⊤
  rot : B.rotationBundle = Q

/-- A marking on a closed combined structure (`ClosedBundle` assumed separately).
An isomorphism to the fixed model on cap. Its rotation must agree with `r`. -/
structure IsMark (j : D → X) (r : D → SO4) (B : Bundle X SpinGaugeGroup) (v : D → SpinGaugeGroup) :
    Prop where
  sm : (B.pull j).SmoothBundleMap 1 ⊤ v
  rot : ∀ d, SpinGaugeGroup.rot (v d) = r d

/-- Equivalence relation for markings on closed combined structures.
Only a continuous isomorphism on whole space, homotopy on cap.
We take `TorusCap.HomotopicToOne` in `SpinGaugeGroup` itself; equivalent to in `GaugeGroup`
for valid inputs, since `GaugeGroup` is a retract. -/
def EquivalentMarkings (j : D → X) (B : Bundle X SpinGaugeGroup) (v : D → SpinGaugeGroup)
    (B' : Bundle X SpinGaugeGroup) (v' : D → SpinGaugeGroup) : Prop :=
  ∃ h, B.Gauge B' 0 h ∧ TorusCap.HomotopicToOne (capGauge j v v' h)

/-- Exterior sector representative. Both bundle and tube frame of
`s` project strictly to those of SO model `Q` (even garbage values!). -/
structure SectorBundle (t : Tube E Y) (Q : FramedBundle E Y SO4)
    (s : FramedBundle E Y SpinGaugeGroup) :
    Prop where
  compatible : s.Compatible t
  rot : s.push SpinGaugeGroup.rot = Q

/-- Equivalence relation for sectors. Continuously isomorphic over SO,
with null discrepancy of frames at seam. -/
def EquivalentSectors (t : Tube E Y) (s s' : FramedBundle E Y SpinGaugeGroup) : Prop :=
  ∃ u, s.bundle.Gauge s'.bundle 0 u ∧ TorusCap.HomotopicToOne
    (fun y => (s'.frame (0, y))⁻¹ * u (t.centralSlice y) * s.frame (0, y))

/-- Filling witness `P` matches background SO glue diagram `Q`. -/
structure FillingBundle (g : Glue E D X Y) (Q : BundleGluing E D X Y SO4)
    (P : BundleGluing E D X Y SpinGaugeGroup) : Prop where
  compatible : P.Compatible g
  rot : P.push SpinGaugeGroup.rot = Q

/-- The exterior sector fills against cap model, producing exactly
this marked closure, with all the compatibility of `BundleGluing`. -/
def Fits (g : Glue E D X Y) (Q : BundleGluing E D X Y SO4)
    (cap : FramedBundle D Y SpinGaugeGroup) (s : FramedBundle E Y SpinGaugeGroup)
    (B : Bundle X SpinGaugeGroup) (v : D → SpinGaugeGroup) : Prop :=
  ∃ P : BundleGluing E D X Y SpinGaugeGroup, FillingBundle g Q P ∧
    P.left = s ∧ P.right = cap ∧ P.whole.bundle = B ∧ P.identifyRight = v

/-- Valid smooth setup for filling, including reference model on cap. -/
structure GluingData (g : Glue E D X Y) (Q : BundleGluing E D X Y SO4)
    (cap : FramedBundle D Y SpinGaugeGroup) : Prop where
  glue_ok : g.Regular
  background_compatible : Q.Compatible g
  cap_ok : SectorBundle g.rightTube Q.right cap
  cap_triv : cap.bundle = 1

/-! ## Projections -/

variable {g : Glue E D X Y} {Q : BundleGluing E D X Y SO4}
  {cap : FramedBundle D Y SpinGaugeGroup} {s : FramedBundle E Y SpinGaugeGroup} {B : Bundle X SpinGaugeGroup} {v : D → SpinGaugeGroup}
  {P : BundleGluing E D X Y SpinGaugeGroup}

theorem FillingBundle.left (h : FillingBundle g Q P) :
    SectorBundle g.leftTube Q.left P.left :=
  ⟨h.compatible.left, congrArg BundleGluing.left h.rot⟩

theorem FillingBundle.right (h : FillingBundle g Q P) :
    SectorBundle g.rightTube Q.right P.right :=
  ⟨h.compatible.right, congrArg BundleGluing.right h.rot⟩

theorem FillingBundle.whole (h : FillingBundle g Q P) :
    SectorBundle g.tube Q.whole P.whole :=
  ⟨h.compatible.whole, congrArg BundleGluing.whole h.rot⟩

theorem FillingBundle.fits (h : FillingBundle g Q P) :
    Fits g Q P.right P.left P.whole.bundle P.identifyRight :=
  ⟨P, h, rfl, rfl, rfl, rfl⟩

theorem Fits.sectorOK (h : Fits g Q cap s B v) :
    SectorBundle g.leftTube Q.left s := by
  obtain ⟨_, hw, rfl, _⟩ := h
  exact hw.left

theorem Fits.closedOK (h : Fits g Q cap s B v) :
    ClosedBundle Q.whole.bundle B := by
  obtain ⟨_, hw, _, _, rfl, _⟩ := h
  exact ⟨hw.compatible.whole.regular_bundle, congrArg FramedBundle.bundle hw.whole.rot⟩

theorem Fits.isMark (h : Fits g Q cap s B v) (hs : GluingData g Q cap) :
    IsMark g.right Q.identifyRight B v := by
  obtain ⟨P, hw, _, rfl, rfl, rfl⟩ := h
  constructor
  · rw [← hs.cap_triv]
    exact hw.compatible.regular_right_map
  · exact congrFun (congrArg BundleGluing.identifyRight hw.rot)

end Yamabe.Clutching.MarkedFillings

end

end

end OAI
