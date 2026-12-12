module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConclusionDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.InputDefs
public import OAI.NumberTheory.Transcendence.Groups.Structure.Jordan

/-!
# Frobenius classes (statement)

Part (vi) of theorem G, in the same geometric-points model as in
`G.ConclusionDefs`. In particular, a geometric conjugacy class defined over
ℚ means a closed orbit on geometric points (ℂ), cut out with ℚ-coefficients.
We include orbit and existence properties over every algebraically closed
subfield too. Thus the single rational system of equations exhibits
the compatibility, for instance when tested over different local fields.
There is no claim of a ℚ-representative or of Frobenius semisimplicity.

In the crystalline assertion the operator is given in de Rham coordinates,
for each choice of `ι`, mapped into ℂ. It is transported to Betti
coordinates by **any** geometric point of the torsor. In particular,
in application to the actual crystalline operator, local transport points
over Qp-bar are included (GL matrices satisfying the torsor equations,
mapped to ℂ via the same embedding: relation locus equations evaluate
in ℂ after embedding). As in part (iv), for points of the component through
P, this uses `ι` to put coefficients of component equations into Qp-bar.
And semisimple parts commute with field embeddings (`ssPart_map`).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open MumfordTate Arith.Local Matrix Filter

variable {n : Type} [DecidableEq n] [Fintype n]

/-- A geometric conjugacy class under `H` defined over ℚ, as a set with
rational equations. It contains a representative over qbar, and is also a
single class when evaluated over algebraically closed subfields. -/
structure RationalOrbit (H : Subgroup (GL n ℂ)) (s : Set (GL n ℂ)) : Prop where
  equations : relationLocus ℚ s = s
  stable : ∀ x ∈ s, ∀ g ∈ H, g * x * g⁻¹ ∈ s
  algebraic : ∃ x ∈ s, IsRationalPoint qbar x
  conjugate (E : Type) [Field E] [Algebra E ℂ] [IsAlgClosed E] {x y}
    (hx : x ∈ s) (hy : y ∈ s) (rx : IsRationalPoint E x) (ry : IsRationalPoint E y) :
    ∃ g ∈ H, IsRationalPoint E g ∧ g * x * g⁻¹ = y

variable {K : IntermediateField ℚ ℂ} (X : Sys K n) (φ : Phi)

/-- Semisimple classes only depending on the place on `L`.
Here `L` is either `K` (ordinary classes under the whole group) or
`qbar` (refined classes under Mumford–Tate). -/
def HasFrobeniusClass (p : Nat.Primes) (ι : qbar →+* PadicAlgCl p)
    (L : IntermediateField ℚ ℂ) (H : Subgroup (GL n ℂ)) : Prop :=
  ∃ s : Set (GL n ℂ), s ⊆ X.group ∧ RationalOrbit H s ∧
    ∀ κ : qbar →+* PadicAlgCl p, SamePlace L ι κ →
      (∀ ℓ, ℓ ≠ p → ∀ σ, IsGeoFrobK K κ σ → ssPart (X.rho ℓ σ) ∈ s) ∧
      (∀ q ∈ relationLocus L {X.P},
        q⁻¹ * X.cr φ p κ * q ∈ X.group ∧ ssPart (q⁻¹ * X.cr φ p κ * q) ∈ s)

/-- Conclusion of theorem G(vi). The transport point clause makes explicit
also that both torsors have points already over qbar. -/
structure FrobeniusClasses : Prop where
  transportPoint : ∃ q ∈ relationLocus K {X.P}, q ∈ relationLocus qbar {X.P} ∧
    IsRationalPoint qbar q
  classes : ∀ᶠ p in cofinite, ∀ ι,
    X.HasFrobeniusClass φ p ι K X.group ∧
    X.HasFrobeniusClass φ p ι qbar (X.mt RI.hod)

end OAI.NumberTheory.Transcendence.Groups.RSys

namespace OAI.NumberTheory.Transcendence.MumfordTate

/-- Class conclusion for all geometric systems. -/
def FrobeniusClassesAll (geo : GeoPred) (φ : Phi) : Prop :=
  AllSys geo (fun _ _ _ _ _ X => X.FrobeniusClasses φ)

/-- Assembly node: Frobenius classes follow from G inputs and
comparison results. -/
def F.ClassTheorem : Prop :=
  ∀ geo t φ, G.Inputs geo t φ →
    AllSys geo (fun _ _ _ _ _ X => X.ComparisonResults) →
    FrobeniusClassesAll geo φ

end OAI.NumberTheory.Transcendence.MumfordTate
