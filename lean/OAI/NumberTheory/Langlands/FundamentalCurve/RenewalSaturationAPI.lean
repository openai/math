module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalFixedAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalBesselAPI
public import OAI.NumberTheory.Langlands.ED.Scalar.AmbientSkew

/-!
# Saturation

At an EC level with waves achieving Bessel on a real orthonormal
list, the quaternion generator J acts as an equivariant isometry
there. On tapes covering that span the skew forms match.
Paper 2, `fc:ht:quaternion`.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections ED

attribute [local instance] InnerProductSpace.complexToReal

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable [R.NeutralTensor]

structure SaturationClaims [Division] (l : t.Label G) (m : PrimeMotion P G)
    (s : Scalar R) (close : Bool) : Prop where
  good {ι : Type} [Fintype ι] (e : ι → m.height s close)
      (he : Orthonormal ℝ e)
      (hw : (m.heightRep s close).HasWaves l.RegularLSC l.slotCost e) (i) :
    s.skew.Good (m.height s close).subtypeₗᵢ (m.heightRep s close).ρ (e i)
  omega {ι : Type} [Fintype ι] (e : ι → m.height s close)
      (he : Orthonormal ℝ e)
      (hw : (m.heightRep s close).HasWaves l.RegularLSC l.slotCost e)
      {d : Type} [Fintype d] {v : (d → ℂ) →ₗ[ℂ] m.height s close}
      {F : Parade P L G d} (hf : F.Realizes l m s v)
      (hcover : ∀ i, e i ∈ Set.range v)
      (x y) (hx : v x ∈ Submodule.span ℝ (Set.range e)) {w} (hw' : 0 < w) :
    s.vomega (F.domain w) (F.T w) x y = s.omega (v x) (v y)

class SaturationAPI [Division] : Prop where
  claims {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G] {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      (ec : ∃ Λ, R.EC Λ) (h : l.RunSetup m) (hs : s.Valid) (close : Bool) :
    SaturationClaims l m s close

theorem SaturationClaims.quaternion [Division] {l : t.Label G}
    {m : PrimeMotion P G} {s : Scalar R} {close : Bool}
    (h : SaturationClaims l m s close)
    (hd : (m.heightRep s close).DenseWaves l.RegularLSC l.slotCost) :
    ∃ Q : QuatStr (m.height s close),
      s.skew.Fits (m.height s close).subtypeₗᵢ Q ∧
      ∀ z x, Q.J ((m.heightRep s close).ρ z x) =
        (m.heightRep s close).ρ z (Q.J x) := by
  apply s.skew.of_dense
  intro S hc hs
  apply hd S hc
  exact fun _ _ e he hw i => hs _ (h.good e he hw i)

end OAI.NumberTheory.Langlands.FundamentalCurve
