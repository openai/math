module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Dial
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.Probe.Slot
public import OAI.NumberTheory.Langlands.DG.DMap.DMapDiag

/-!
# One-axis sounding equipment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

abbrev axleK (d : ℕ) := Probe.shape ℚ (one d)
abbrev axle (d : ℕ) (C : DGCat.{0}) := Probe.cat ℚ (one d) C
abbrev tap (d : ℕ) (C : DGCat.{0}) (x : ℚ) : (axle d C).Obj ⥤ C.Obj :=
  Probe.eval ℚ (one d) C (pt x)
abbrev pipe (d : ℕ) {C D : DGCat.{0}} (F : C ⟶ D) : axle d C ⟶ axle d D :=
  F.diag (axleK d)

/-- Complete price on a dg category. -/
structure Drum (C : DGCat.{0}) [Stable C] where
  P : Price C.triCat
  full : P.Complete

/-- A probe attached to a dial. -/
structure Sonar (d : ℕ) (X : Dial) where
  C : DGCat.{0}
  [stable : Stable C]
  base : Drum C
  see : X.C ⟶ axle d C

attribute [instance] Sonar.stable

variable [PricingAPI] {C : DGCat.{0}} [Stable C]

abbrev Drum.sound (D : Drum C) (d : ℕ) (z : ℍ) : Price (axle d C).triCat :=
  Probe.price (one d) ⟨D.P, D.full⟩ (here z)

abbrev Drum.loop (D : Drum C) (d : ℕ) (z : ℍ) : Drum (axle d C) where
  P := D.sound d z
  full := Probe.complete ..

abbrev Drum.slot (D : Drum C) (d : ℕ) : RatSlot :=
  Probe.slot (tests ℚ (one d) C) D.P (D.sound d)

def Sonar.TruePrice {d X} (s : Sonar d X) : Prop :=
  ∀ z, (X.price z).Display (s.base.sound d z) s.see.h

def Book.Ready (b : Book) (d : ℕ) : Prop :=
  ∀ {E : DGCat.{0}} [Stable E] (D : Drum E), b.Allows d (D.slot d)

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
