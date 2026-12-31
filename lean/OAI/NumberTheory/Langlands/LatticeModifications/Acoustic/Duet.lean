module

public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.Portable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Install
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric

/-!
# Physical-system identification

Festival's physical models (e.g. ingredients in pressure waveforms):
they read the digits of the P1 physical system itself. Statement with
explicit field and grouping hypotheses.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith

namespace Acoustic

variable [HaveSun]
  {B : Base} [B.Valid] {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  {f : Festival B P R}

theorem house_physical [SlopeTensor B.R] [GenericKit.{0}] [VelocityKit.{0}]
    [Grouping B.R] [GroupingEval B.R] (hf : f.Headliner) :
    f.house.system.Correct ∧
    ∀ (p : Nat.Primes) (e : (B.prime p).Eval) (w : PosReal) D U,
      ((f.choir e).model w).read D U = (f.house.system.modelAt w e).read D U := by
  have h := hf.house.portable
  refine ⟨h, fun p e w D U => ?_⟩
  let d := f.house.system
  have eq : (d.act w p).sample ⟨D,U⟩ = (f.screen.slot w).sample ⟨D,U⟩ :=
    ((d.states w p).rep.inj ..).mp (h.rep_sample w p ⟨D,U⟩)
  exact congrArg ((d.states w p).eval e) eq.symm

end Acoustic

end OAI.NumberTheory.Langlands.LatticeModifications
