module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Host.SoundReturn
public import OAI.NumberTheory.Langlands.HilbRep.Recurrent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.DrillExists
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.RealizeTip
import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Fixed renewal at an EC level

Produce fixed witnesses using a drift-free drill with stable probes.
The two horizontal heights then coincide, and we can also sample to
approximate at any chosen width.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace
open Filter Topology Arith
open Cardinal

namespace Host

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable [DeviationAPI]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable (k : Host l m s)
include k

/-- It suffices to produce firm ambient witnesses and parades. -/
theorem fixedClaims_of_encore
    (p : ∀ (c : Bool) {d : Type} [Fintype d] (v : (d → ℂ) →ₗ[ℂ] m.height s c),
      Encore l m s c v) :
    FixedClaims l m s where
  height :=
    le_antisymm
      (k.height_le (fun v => (p false v).parade) true)
      (k.height_le (fun v => (p true v).parade) false)
  parade v := (p _ v).parade
  approximates c _ _ U v hv := by
    obtain ⟨_,r⟩ := (p c (v.codRestrict _ hv)).parade
    exact k.approximates r U
  ambient c _ _ v hv := by
    obtain ⟨A,a,e,w⟩ := (p c (v.codRestrict _ hv)).ambient
    exact ⟨A, a, LinearMap.ext e, w⟩

variable [LimitsAPI] [DiagonalAPI] [RelAPI] [RunnerAPI] [VerticalAPI]

/-- Recurrence holds in the application via Bessel. -/
theorem fixedClaims (recurs : ∀ c, (m.heightRep s c).Recurrent)
    (ec : ∃ Λ, R.EC Λ) :
    FixedClaims l m s := by
  obtain ⟨_,ec⟩ := ec
  refine k.fixedClaims_of_encore ?_
  intro c d _ v
  have b := k.ball c
  have : TopologicalSpace.SeparableSpace (m.height s c) := (recurs c).separable
  obtain ⟨_,a⟩ := b.drill_fixed (recurs c).returns v
  obtain ⟨_,_,r,sound⟩ := k.soundReturn (c := c) (U := UFrame.omega) ec
    (mk_le_aleph0.trans_lt (aleph0_lt_continuum.trans ec.large.cof_gt))
  exact encore k r sound ((a.mono UFrame.omega_le_atTop).beat b (P.place ⟨2,Nat.prime_two⟩))

end Host
end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
