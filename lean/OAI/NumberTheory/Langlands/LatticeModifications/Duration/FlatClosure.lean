module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.FlatAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner

import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Criterion
import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Closure
import OAI.NumberTheory.Langlands.BF.SingularClosure
import OAI.NumberTheory.Langlands.FBLMSConv
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Duration criterion for headliners
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open ArithmeticIntersections Arith Filter

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}] [HaveTrajectory]
variable {B : Base} [B.Valid] [SlopeTensor B.R]
  {T : PlaceTower} {K : LabelKit} {R : RateAtlas K} {f : Festival B T R}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} [(B.prime p).Central]
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {r : Station I l y} {A : Badges} {U : UFrame I}

public theorem flatCriterion (hf : f.Headliner) (g : Encore (B.prime p))
    (hr : r.Valid U A) {W : I → ℝ} {d : I → Badge → ℝ}
    (hw : ∀ᶠ i in U.f, 0 < W i)
    (hd : ∀ᶠ i in U.f, ∀ b ∈ A, 0 < d i b) :
    FlatCriterion f r A U W d := by
  have := hf.blue
  have := hf.lift
  exact (fractionEstimate r A f hr (hf.ready p)
    (tautPlayback hf g hr) (fun _ => FB.convolution _) g W d).criterion hr hw hd

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
