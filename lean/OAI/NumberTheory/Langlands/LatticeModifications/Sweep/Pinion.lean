module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Gear
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Sonar

/-!
# Pinion: testing an actual gate by readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

/-- Parameter-arrow detecting through a transfer. Already put in
displayed form, at scale one. -/
structure Pinion (X Y : Dial) where
  src : X.C ⟶ Y.C
  tgt : X.C.Obj → Y.C.Obj
  ray (v) : src.obj v ⟶ tgt v
  cone : X.C ⟶ Y.C

namespace Pinion

open Probe

variable {X Y : Dial} {d : ℕ} (P : Pinion X Y)

/-- Gate realized on a pinion, fee at price z on Y. -/
def gate (z : ℍ) : Gate X where
  E := Y.C
  Q := Y.price z
  G := P.cone

/-- Exactness/object-wise triangle and pricing checks. -/
structure Valid (m : Meter) (a b : ℝ) : Prop where
  triangle (v) : ∃ f : P.tgt v ⟶ P.cone.obj v, Y.C.triCat.tri (P.ray v) f
  source : X.Shows Y P.src 1
  target : m.Clutches X Y P.tgt a b 1

/-- Defect (mass minus modulus of charge) in the cone reading is
controlled by tolerance times source reading mass. This avoids
normalizations internal to an actual station. -/
def Hit (s : Sonar d Y) (ε : ℝ) (v : X.C.Obj) (x : ℚ) : Prop :=
  let F := s.see.h ⋙ tap d s.C x
  let Q := s.base.P
  Q.mass (F.obj (P.cone.obj v)) - ‖Q.Z (F.obj (P.cone.obj v))‖ ≤
    ε * Q.mass (F.obj (P.src.obj v))


/-- Rank comparison with the full transfer. Typically follows from
factorization, after a scaling display. -/
def Scans {T U : X.C.Obj ⥤ X.C.Obj} (β : T ⟶ U) (r : ℝ) : Prop :=
  ∀ z f v,
    r * miss (X.price z) f (β.app v) ≤ miss (Y.price z) f (P.ray v)

end Pinion

open Probe

/-- Quantitative interface, uniform in stations and pinions. -/
class PinionAPI [PricingAPI] : Prop where
  covers (d : ℕ) (z : ℍ) (t : ℝ) :
    ∃ k ≥ 1, ∀ {X Y : Dial} {P : Pinion X Y} {m a b}
        {T U} {β : T ⟶ U} {r} {s : Sonar d Y},
      s.TruePrice → P.Valid m a b → P.Scans β r →
      (P.gate z).Covers β t r k
  assay (d : ℕ) (z : ℍ) (minTest : ℝ) (m : Meter) : m.OK →
    ∃ tests : Finset ℚ, (∀ x ∈ tests, minTest ≤ (x:ℝ)) ∧
      ∀ {η : ℝ}, 0 < η → ∃ ε > 0,
        ∀ {X Y : Dial} {P : Pinion X Y} {s : Sonar d Y} {a b},
          s.TruePrice → P.Valid m a b → a ≤ ε → |b| ≤ ε →
          (P.gate z).Fits z η ∧
          ∀ v, (∀ x ∈ tests, P.Hit s ε v x) →
            (P.gate z).fee v ≤ η * (X.price I).mass v

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
