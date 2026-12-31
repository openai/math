module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Defs
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.SupportLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device
public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Gantry

/-!
# Multi-tile calibration criterion

Interface from the gluing induction to the application.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capstan

open _root_.CategoryTheory Limits DG Calibration Collapse Kneeboard

/-- Thick support test in the display. -/
def sp {d : Desk} {D : DGCat.{0}} (m : d.E → Mark D) (e : d.E) (X : D.Obj) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (m (n • e)).arrow X = 0

/-- Two levels of marks, and basic support behavior independent of prices. -/
structure Wheel (d : Desk) (C D : DGCat.{0}) [Stable C] [Stable D] where
  L : C ⟶ D
  m : d.E → Mark D
  a : d.E → Mark C
  k : ℕ
  law : Mark.Law m
  backs (e) : (a e).BacksMap (m e) L
  flat (X) : Nonempty ((m (k • d.top)).obj X ≅ X)
  zero (X) : (m (k • d.top)).arrow X = 0
  pos : 0 < k
  apart {e f} : d.apart e f → ∀ X, sp m e X → sp m f X → IsZero X

namespace Wheel

variable {d : Desk} {C D : DGCat.{0}} [Stable C] [Stable D]
    (W : Wheel d C D)
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    (P : Price C.triCat) (Q : Price D.triCat) (S : ActionA C.triCat.ac N)

def Low (r : List d.E) : Prop :=
  ∀ e ∈ r, LowGear Q (W.m e)

/-- The compatibility and Kneeboard resolution guarantee at our price. -/
structure Ready : Prop where
  shows : W.L.Shows P Q 1
  session {e f} : Gantry P Q W.L W.m e f (W.a e) (W.a f) → Session S (W.a e) (W.a f)
  regular : Regular S

/-- Wherever there's a formula, our charge agrees with an admissible one. -/
def Agrees (s : d.Script) (g : C.triCat → ℝ) : Prop :=
  ∀ r b, d.Formula s r b → ∃ f ∈ dir S P,
    ∀ X, Joint (sp W.m) r (W.L.obj X) → g X = f X

end Wheel

/-- Any such locally admissible bounded charge is admissible — provided the
pricing is high enough for finitely many marks. -/
def Earn (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] (d : Desk) (s : d.Script) : Prop :=
  ∀ {C D : DGCat.{0}} [Stable C] [Stable D] (W : Wheel d C D),
    ∃ r, ∀ {P Q} {S : ActionA C.triCat.ac N},
      W.Ready P Q S → W.Low Q r → Lit S P → P.Complete →
      ∀ {g}, IsCharge g → (∃ K, Bound P g K) → W.Agrees P S s g → g ∈ dir S P

end OAI.NumberTheory.Langlands.LatticeModifications.Capstan
