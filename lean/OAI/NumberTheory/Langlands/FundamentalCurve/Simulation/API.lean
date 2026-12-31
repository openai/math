module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Seeds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.Lab

/-!
# Simulation in EC arithmetic
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Simulation

open ArithmeticIntersections

class API : Prop where
  simulate {R : Arith} [R.Full] {Λ} (ec : R.EC Λ) (r : Elim.Resources R) : CanSimulate R.N

end OAI.NumberTheory.Langlands.FundamentalCurve.Simulation
