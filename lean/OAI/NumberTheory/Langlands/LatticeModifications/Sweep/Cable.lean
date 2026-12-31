module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Carry
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Berth.Report

/-!
# Coupling to contact operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

/-- The bare operations for one sweep step. We need only:
* the arrow at T;
* a joint arrow on each object (carrying probe X);
* some parameters. -/
structure Cable (d : ℕ) (X Y : Dial) where
  T : X.C.Obj ⥤ X.C.Obj
  U : X.C.Obj ⥤ X.C.Obj
  α : T ⟶ U
  A : X.C.Obj → (axle d Y.C).Obj
  B : X.C.Obj → (axle d Y.C).Obj
  β : ∀ v, A v ⟶ B v
  /-- Step label -/
  t : ℚ
  /-- Positive-width test -/
  y : ℚ
  /-- Ribbon factor needed for normalization -/
  r : ℝ
  /-- Aperture -/
  a : ℝ

variable {d : ℕ} {X Y : Dial}

def Cable.shuttle (C : Cable d X Y) (v : X.C.Obj) : Y.C.Obj :=
  (tap d Y.C C.t).obj (C.B v)

def Stand.Carries (R : Stand Y) (a : Y.C.Obj) (h : ℝ) : Prop :=
  ∃ b, Nonempty (a ≅ b) ∧ ∃ m ≤ h, R b m

section
variable [PricingAPI]

/-- Kinematic checks on a cable. `alpha` says that, at `y`, the
missed rank matches the bare T arrow, as in a display comparison.
`motion`: S is a zero width motion. -/
structure Cable.Live (C : Cable d X Y) (s : Sonar d Y) (m : Meter) : Prop where
  pos : 0 < C.r
  ty : C.t ≤ C.y

  motion : m.Clutches X Y C.shuttle C.a 0 C.r
  static (u : ℚ) : m.Small I C.a ((u:ℝ) - C.t) (1/256) →
    ∀ v, Drift (X.price I) (s.base.sound d I) C.r (1/256) v
      ((s.listen u).obj (C.B v))
  source (u : ℚ) : C.y ≤ u →
    ∀ v p, (X.price I).Ge p v →
      (s.base.sound d I).Ge p ((s.listen u).obj (C.A v))
  alpha (v z f) :
    miss (s.base.sound d z) f ((s.listen C.y).h.map (C.β v)) =
      miss (X.price z) f (C.α.app v)

end

def Cable.Fits (C : Cable d X Y) (w : Watch) : Prop :=
  C.a ≤ w.r ∧ (C.y:ℝ) ≤ C.t + w.r

/-- Match of input-scale-normalized missed ranks in an isomorphism
square. -/
def IsoArrow {W : Type} [Category.{0} W] {a b c d : W}
    (f : a ⟶ b) (g : c ⟶ d) : Prop :=
  ∃ (i : a ≅ c) (j : b ≅ d), f ≫ j.hom = i.hom ≫ g

namespace Cable

variable {X Y : Berth} {S : X.slot.Act ⥤ Y.slot.Act}

/-- Coupling of S to the transfer in the berth. Also asks for the
stand condition, with a (possibly nonuniform) cost parameter. -/
structure Seat (C : Cable d X.dial Y.dial)
    (S : X.slot.Act ⥤ Y.slot.Act)
    (P : Y.dial.C ⟶ Y.dial.C)
    (R : Stand Y.dial) (L : ℝ) : Prop where
  exact : TriCat.Exact S
  shows : Y.dial.Shows Y.dial P C.r

  obj (v) : Nonempty (Y.enter.obj (S.obj v) ≅ P.obj (C.shuttle (X.enter.obj v)))
  carries (u : ℚ) : |(u:ℝ)| ≤ 1 → ∀ v,
    R.Carries (P.obj ((tap d Y.dial.C u).obj (C.A (X.enter.obj v)))) (L * (X.slot.P I).mass v)

/-- Prep: βT with the right normalization. -/
def Routed (C : Cable d X.dial Y.dial)
    {T U : X.slot.Act ⥤ X.slot.Act} (α : T ⟶ U) : Prop :=
  ∀ f v, shortfall α f v =
    C.r * miss (X.dial.price I) f (C.α.app (X.enter.obj v))

/-- Regular: βS receiving from seed action, with the right
normalization. -/
structure Loaded (C : Cable d X.dial Y.dial)
    (P : Y.dial.C ⟶ Y.dial.C)
    (R : Stand Y.dial) (L : ℝ)
    {F : X.slot.Coef ⥤ Y.slot.Act} {t : ℚ}
    (β : (X.slot.Γ t ⋙ F) ⟶ S) : Prop where
  agree (v) : IsoArrow (Y.enter.map (β.app v))
    (P.h.map ((tap d Y.dial.C C.t).map (C.β (X.enter.obj v))))
  mass (a) : (Y.slot.P I).mass (F.obj a) ≤ L * X.slot.Q.mass a
  carries (a) : R.Carries (Y.enter.obj (F.obj a)) (L * X.slot.Q.mass a)

end Cable

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
