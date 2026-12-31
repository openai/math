module

public import OAI.NumberTheory.Langlands.LatticeModifications.Festival.Motions
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.Physical
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.Base.PalettesBase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Paint
public import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# A joint arithmetic festival

Root API for worlds. A single festival covers all donors and velocities.
Simultaneously marked flow, literal archive, physical motion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Festival

open ArithmeticIntersections Arith Mixed Reel Meters

variable [HaveSun]
variable {B : Base} [B.Valid] [SlopeTensor B.R]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable (f : Festival B P R)
variable [GenericKit.{0}] [VelocityKit.{0}]

abbrev house : BX.Physical B P where
  kit := K
  atlas := R
  sky := f.sky
  lift := f.lift
  screen := f.screen

/-- Criteria for headlining: an equipped and ready festival, with
a joint marking on both the motions and a flow, together with
a literal archive sharing the marking. -/
structure Headliner : Prop where
  lift : f.lift.Good
  screen : f.screen.Valid Set.univ f.sky.gen.rate 1
  slot (w : PosReal) : (f.screen.slot w).Valid Set.univ Physical.rate w
  rate (w L) : f.sky.gen.rate (R w L) = w * Physical.rate L
  ready (p : Nat.Primes) [(B.prime p).Central] : f.Ready p
  tickets : ∃ (s : Spindle B.R) (d : Flow B s) (m : Marking B) (a : Archive B),
    s.Valid B.pal Set.univ 1 ∧ d.Good P ∧ a.Valid ∧
    d.marking P ≤ m ∧ f.mark ≤ m ∧
    m.Sound ∧ m.Joint ∧ Marking.Joint (a.marking ⊔ m)

lemma Headliner.blue {f : Festival B P R} (h : f.Headliner) : f.sky.Blue := by
  have := h.lift
  exact f.lift.blue

lemma Headliner.house {f : Festival B P R} (h : f.Headliner) : f.house.Valid :=
  ⟨h.lift, h.screen, h.rate⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Festival

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith

class HeadlinerAPI : Prop where
  present [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
      (B : Base) [B.Valid] [SlopeTensor B.R] (P : PlaceTower) :
    ∃ (K : LabelKit) (R : RateAtlas K) (f : Festival B P R), f.Headliner

end OAI.NumberTheory.Langlands.LatticeModifications
