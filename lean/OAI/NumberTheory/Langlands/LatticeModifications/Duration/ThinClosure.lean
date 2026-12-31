module

public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Stamping
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Thin
import OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close.Closure
import OAI.NumberTheory.Langlands.BF.SingularClosure
import OAI.NumberTheory.Langlands.FBLMSConv
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Uniform packet comparison for a headliner
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open ArithmeticIntersections Arith Filter

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R]
  {T : PlaceTower} {K : LabelKit} {R : RateAtlas K} {f : Festival B T R}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} [(B.prime p).Central]
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {r : Station I l y} {A : Badges} {U : UFrame I}

public theorem thin [HaveTrajectory] (hf : f.Headliner) (hr : r.Valid U A) :
    Thin f r A U := by
  have := hf.blue
  have := hf.lift
  have := Campus.Close.feedbackKit
  have hd := hf.ready p
  intro H d hp flex
  exact thin_of _ _ _ hr (clear_all hr) (fun _ => FB.convolution _)
    (bridge hf hr).playback hd (FeedbackKit.feedback _ hd.rigorous) hp flex

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
