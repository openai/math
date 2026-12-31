module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Shadow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.PNT.Primes
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction

/-!
# Read valid motions as wire actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith

variable {B : Base} [B.R.Ambient] [CoreAPI]
variable {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]

theorem listen (M : PrimeMotion B.P G) (h : M.Valid) (t : M.Horizon) :
    Reads M := by
  have a := (h.sample t).action
  exact {
    valid := h.sample t
    action := a
    core := fun {X Y} => a.D_mem (X := X) Y
    turn := fun {X Y} z _ => a.D_eval (X := X) z Y }

theorem listenAll [B.Regular] [B.R.IsDense] [PNT.PrimeTheorem] :
    ReadsAll B where
  scalar := listen _ (scalar_valid B) (scalar_horizon B)
  reads := listen

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
