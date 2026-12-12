module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Model
public import OAI.NumberTheory.Transcendence.Geo.An.CP
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Action

/-!
# A finite theta system uniformizing Siegel space

We use arbitrary rational characteristics within sufficiently high level.
The good locus can simply be given by coordinate nonvanishing conditions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Exponential.Siegel Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

variable {g : ℕ}

open Analytic AlgebraicGeometry.PSpace

variable {ι : Type}

def thetaCoords (ch : ι → TChar g) (τ : Mat g) (i : ι) : ℂ := θ₀ (ch i) τ

def thetaGood (blocks : Set (Set ι)) : Set (CP ι) :=
  {x | ∀ s ∈ blocks, ∃ i ∈ s, InChart x i}

variable [Nonempty ι]

def thetaMap (ch : ι → TChar g) (τ : Mat g) : CP ι := CP.proj (thetaCoords ch τ)

/-- Properties of a system of theta characteristics for uniformization. -/
structure ThetaSystem (ch : ι → TChar g) (blocks : Set (Set ι)) : Prop where
  rep {τ : Mat g} (h : IsSiegel τ) : Rep (thetaMap ch τ) (thetaCoords ch τ)
  good {τ : Mat g} (h : IsSiegel τ) : thetaMap ch τ ∈ thetaGood blocks
  immersion {D : Loc g} (τ : Dom D) : HolImmersionAt (fun z => thetaMap ch z.val) τ
  orbit : Set.Finite (Set.range (fun (γ : Gamma g) (τ : {τ // IsSiegel τ}) =>
    thetaMap ch (γ.act τ.val)))
  proper (K : Set (CP ι)) (h : K ⊆ thetaGood blocks) (hK : IsCompact K) :
    ∃ L : Set (Mat g), (∀ z ∈ L, IsSiegel z) ∧ IsCompact L ∧
      ∀ τ, IsSiegel τ → thetaMap ch τ ∈ K → ∃ γ : Gamma g, γ.act τ ∈ L
  extension (f : ℂ → CP ι) (τ : ℂ → Mat g)
      (h : ∀ z : ℂ, z.re < 0 →
        IsSiegel (τ z) ∧ AnalyticAt ℂ τ z ∧ thetaMap ch (τ z) = f (Complex.exp z)) :
    ∃ x, Tendsto f (𝓝[≠] 0) (𝓝 x)

class FiniteTheta : Prop where
  system {g : ℕ} (s : Set (TChar g)) (hs : s.Finite) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (ch : ι → TChar g) (blocks : Set (Set ι)),
      s ⊆ Set.range ch ∧ ThetaSystem ch blocks


end OAI.NumberTheory.Transcendence.MixedTate.Jets
