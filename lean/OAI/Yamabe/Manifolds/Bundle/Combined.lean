module
public import OAI.Yamabe.Manifolds.Bundle.FrameAdjustment
public import OAI.Yamabe.Monopole.SpinGauge

namespace OAI

/-! # Combined structures

A combined structure over `P : Bundle X SO4` means simply

```
B : Bundle X SpinGaugeGroup
```

with `B.rot = P`. We arrange strict projection of bundles (including their
frame representatives), to suppress uninteresting transports.

Ordinary bundle validity and homomorphism predicates apply; on an
isomorphism we track separately its projection, particularly the case
when the projection is the identity (`Gauge`).
-/

@[expose] public section
noncomputable section

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole
variable {X : Type}

/-- Rotation bundle. -/
def rotationBundle (B : Bundle X SpinGaugeGroup) : Bundle X SO4 := B.push SpinGaugeGroup.rot

/-- Gauge bundle modulo central sign (an actual gauge bundle needs spin). -/
def adjointGaugeBundle (B : Bundle X SpinGaugeGroup) : Bundle X AdjointGaugeGroup :=
    B.push SpinGaugeGroup.adj

/-- Gauge isomorphism preserving the rotation part.
Normally used when `B.rot = C.rot`. -/
def Gauge [TopologicalSpace X] [Space X] (B C : Bundle X SpinGaugeGroup) (n : ℕ∞)
    (u : X → SpinGaugeGroup) : Prop :=
  B.SmoothBundleMap C n u ∧ ∀ x, SpinGaugeGroup.rot (u x) = 1

/-- Gauge isomorphism over a set, preserving the rotation part there. -/
def GaugeOn [TopologicalSpace X] [Space X] (B C : Bundle X SpinGaugeGroup)
    (n : ℕ∞) (u : X → SpinGaugeGroup) (s : Set X) : Prop :=
  B.SmoothBundleMapOn C n u s ∧ ∀ x ∈ s, SpinGaugeGroup.rot (u x) = 1

/-- Refit a combined structure to project to `P` along a given raw isomorphism. -/
def fit (B : Bundle X SpinGaugeGroup) (P : Bundle X SO4) (u : X → SpinGaugeGroup) :
    Bundle X SpinGaugeGroup :=
  B.refit SpinGaugeGroup.rot SpinGaugeGroup.split P u

/-- Rotation projection of a spin structure. -/
def spinRot (S : Bundle X Spin4) : Bundle X SO4 := S.push Spin4.rot

/-- Make a combined structure from a spin structure and gauge bundle. -/
def spinCombine (S : Bundle X Spin4) (R : Bundle X GaugeGroup) : Bundle X SpinGaugeGroup :=
  (S.prod R).push SpinGaugeGroup.proj

end Yamabe.Manifolds.Bundle

namespace Yamabe.Monopole

/-- Undo `SpinGaugeGroup.proj (s, g)` for fixed `s`. -/
def SpinGaugeGroup.unspin (s : Spin4) (k : SpinGaugeGroup) : GaugeGroup :=
  SpinGaugeGroup.vert ((SpinGaugeGroup.spin s)⁻¹ * k)

end Yamabe.Monopole

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole
variable {X : Type}

/-- Given `B` with `B.rot = S.spinRot`, invert `S.spinCombine`. -/
def spinExtract (S : Bundle X Spin4) (B : Bundle X SpinGaugeGroup) : Bundle X GaugeGroup :=
  (S.prod B).push (fun sk => SpinGaugeGroup.unspin sk.1 sk.2)

variable (B : Bundle X SpinGaugeGroup) (S : Bundle X Spin4) (R : Bundle X GaugeGroup) (x y : X)

@[simp] theorem frame_rotationBundle : B.rotationBundle.frame x y = SpinGaugeGroup.rot (B.frame x y) := rfl
@[simp] theorem frame_adjointGaugeBundle : B.adjointGaugeBundle.frame x y = SpinGaugeGroup.adj (B.frame x y) := rfl
@[simp] theorem frame_spinRot : S.spinRot.frame x y = Spin4.rot (S.frame x y) := rfl
@[simp] theorem frame_spinCombine :
    (S.spinCombine R).frame x y = SpinGaugeGroup.proj (S.frame x y, R.frame x y) := rfl
@[simp] theorem frame_spinExtract (S : Bundle X Spin4) (B : Bundle X SpinGaugeGroup) (x y : X) :
    (S.spinExtract B).frame x y = SpinGaugeGroup.unspin (S.frame x y) (B.frame x y) := rfl

variable {B} [TopologicalSpace X] [Space X]
  {C : Bundle X SpinGaugeGroup} {n : ℕ∞} {u : X → SpinGaugeGroup}

theorem Gauge.smoothBundleMap (h : B.Gauge C n u) : B.SmoothBundleMap C n u := h.1
theorem Gauge.rotationBundle (h : B.Gauge C n u) : ∀ x, SpinGaugeGroup.rot (u x) = 1 := h.2

variable {s : Set X}

theorem GaugeOn.smoothBundleMapOn (h : B.GaugeOn C n u s) : B.SmoothBundleMapOn C n u s := h.1
theorem GaugeOn.rotationBundle (h : B.GaugeOn C n u s) : ∀ x ∈ s, SpinGaugeGroup.rot (u x) = 1 := h.2

end Yamabe.Manifolds.Bundle

end

end

end OAI
