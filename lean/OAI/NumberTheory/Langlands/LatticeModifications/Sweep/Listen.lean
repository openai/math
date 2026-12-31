module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Sonar
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Watch

/-!
# Static sounding data
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

variable {d : ℕ} {X : Dial}

/-- One tap of the sonar; see also `Sonar.see`, map into
the full probe. -/
abbrev Sonar.hear (s : Sonar d X) (y : ℚ) : X.C ⟶ s.C :=
  s.see ≫ (vert s.C (Probe.corner (one d) (pt y))).arr

/-- Listen to the Y-width while carrying another probe axis X. -/
abbrev Sonar.listen (s : Sonar d X) (y : ℚ) : axle d X.C ⟶ axle d s.C :=
  pipe d (s.hear y)

variable [PricingAPI]

structure Sounding (s : Sonar d X) (w : Watch) (t : ℝ) (y : ℚ)
    {A B : (axle d X.C).Obj} (β : A ⟶ B) (p f e h : ℝ) : Prop where
  ty : t ≤ y
  yt : (y:ℝ) ≤ t + w.r
  floor : activeFloor p f
  target (u : ℚ) : |↑u - t| ≤ 7*w.r →
    (s.base.sound d I).Icc (p - 2/25) (p + 2/25) ((s.listen u).obj B)
  mass (u : ℚ) : |↑u - t| ≤ 7*w.r →
    (s.base.sound d I).mass ((s.listen u).obj B) ≤ h
  source (u : ℚ) : |↑u - t| ≤ 7*w.r → y ≤ u →
    (s.base.sound d I).Ge (p - 2/25) ((s.listen u).obj A)
  start : miss (s.base.sound d I) f ((s.listen y).h.map β) ≤ e

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
