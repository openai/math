module

public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.CoeffDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupFull
public import OAI.NumberTheory.Transcendence.Lefschetz.Conj
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open Groups MixedTate.Modular.Weight Matrix Arith.Local Filter
open scoped ComplexConjugate

open Companions

/-- The code matching f: via presentation on a stage, good traces
using one auxiliary prime (with indexing convention as in IndexedPeriod). -/
def TraceMatch (geo : GeoPred) (bar : Bool) (f : Form) (U : Fam (Tag ⊥) (Fin 2)) : Prop :=
  ∃ (n : FI) (X : Sys ⊥ n), geo ⊥ X ∧
    ∃ (r : X.group →* GL (Fin 2) ℂ), Regular r ∧ code X r = U ∧
      ∃ ℓ : Nat.Primes, ∀ᶠ p : Nat.Primes in cofinite,
        ∀ (i : qbar →+* PadicAlgCl p) (σ : GK ⊥), IsGeoFrobK ⊥ i σ →
          (r ⟨X.rho ℓ σ, X.rho_mem_group ℓ σ⟩).val.trace =
            if bar then conj (f.a p) else f.a p

/-- The full comparison on the coefficient component (in
restriction-of-scalars coordinates of Companions). -/
def ComponentPeriod {E : IntermediateField ℚ ℂ} {d : FI} (b : Module.Basis d ℚ E)
    (Y : Sys ⊥ (Fin 2 × d)) (P : GL (Fin 2) ℂ) : Prop :=
  pick b (Fin 2) (algebraMap E ℂ) * Y.P.val =
    P.val * pick b (Fin 2) (algebraMap E ℂ)

/-- Identification also in the coefficient-action picture. In particular
by uniqueness up to algebraic bases, every such matrix is a KS period
and vice versa (allowing all algebraic bases on the component). -/
structure CoefficientCoverage (geo : GeoPred) : Prop where
  exists_obj (bar : Bool) (f : Form) :
    ∃ E : IntermediateField ℚ ℂ, NumberField E ∧
      ∃ U, Obj (geo ⊥) E U ∧ TraceMatch geo bar f U
  restriction (E : IntermediateField ℚ ℂ) [NumberField E] :
    ResAdequacy (E := E) (geo ⊥)
  component {E : IntermediateField ℚ ℂ} [NumberField E] {d : FI}
    (b : Module.Basis d ℚ E) {bar : Bool} {f : Form} {U : Fam (Tag ⊥) (Fin 2)} {Y}
    (hy : IsRes b (geo ⊥) U Y) (hm : TraceMatch geo bar f U) :
    (∃! P, ComponentPeriod b Y P) ∧
    (∀ P, ComponentPeriod b Y P → IndexedPeriod geo bar f P)

open AlgebraicGeometry in
structure PeriodsOfNewforms : Prop
    extends Full (Geometric Deep.comparisonPP) (sysRule Deep.comparisonPP ⊥) where
  /-- Corroboration that kappaJump in geometric comparisons over ℚ is
  indeed conjugation on Betti cohomology. -/
  real_frobenius :
    ∃ h : (Sp.pt (algebraMap ℚ ℂ)).conj = Sp.pt (algebraMap ℚ ℂ),
    ∀ (X : Cell (SchFT ℚ)) (i : ℤ)
      (ι : Type) [DecidableEq ι] [Fintype ι]
      (a : X.Frames (algebraMap ℚ ℂ) i ι),
      (kappaJump a.period).val =
        (LinearMap.toMatrix a.b a.b (X.conjB h ℚ i).toLinearMap).map (algebraMap ℚ ℂ)
  coefficients : CoefficientCoverage (Geometric Deep.comparisonPP)
  bases {f : Form} {P Q B D : GL (Fin 2) ℂ} :
    HasPeriod (Geometric Deep.comparisonPP) f P →
    IsRationalPoint qbar B → IsRationalPoint qbar D → P * B = D * Q →
    HasPeriod (Geometric Deep.comparisonPP) f Q

end OAI.NumberTheory.Transcendence.MumfordTate.CForms
