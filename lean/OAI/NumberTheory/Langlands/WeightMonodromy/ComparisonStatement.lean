module

public import OAI.NumberTheory.Langlands.FRep.TraceMember.Label
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.WD.Map

/-!
# Theorem B: exact local compatibility

We state a strengthening across coefficient primes.
Family statements quantify over *all possible* members satisfying the hypothesis
of degree-one first trace agreement with the reference `a`. The single field `E`
works uniformly even in this formulation.

`TraceMember` bundles a continuous, finitely ramified semisimple representation
with its coefficient prime and embedding. `TraceMember.Match` expresses the
canonical matching of tensor classes (both with and without adjoining Tate);
`TraceMember.Label` the classes (with Tate).
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep

variable [PeriodRings] [LocalWDData]
variable {F : Type} [Field F] [NumberField F]
variable (a : TraceMember F)
variable (E : IntermediateField ℚ (AlgClosure ℚ))

/-- The conclusion for a given reference member and field of models. -/
structure Compatible : Prop where
  self : a.Agrees a
  geometric {b : TraceMember F} : a.Agrees b → b.X.Geometric
  match_classes {b c : TraceMember F} : a.Agrees b → a.Agrees c →
    ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K),
      b.Match c f
  label {b : TraceMember F} : a.Agrees b →
    ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K) {V}, b.Label f V →
      V.Geometric ∧ V.Semisimple ∧ V.SameTrace b.ι V b.ι
  labels_ht {b c : TraceMember F} : a.Agrees b → a.Agrees c →
    ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K) {V W},
      b.Label f V → c.Label f W → V.SameTrace b.ι W c.ι →
      (∀ τ : K →+* AlgClosure ℚ, V.ht (b.ι.comp τ) = W.ht (c.ι.comp τ)) ∧
        V.arithWeight = W.arithWeight
  model (v : FinPlace F) : ∃ M : WD E (LocalWeil v.Comp), ∀ {b : TraceMember F},
    a.Agrees b → (M.map (b.ι.comp (algebraMap E (AlgClosure ℚ)))).Iso (b.X.wd v)
  model_label {b : TraceMember F} : a.Agrees b →
    ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K) {V},
      b.Label f V → ∀ v : FinPlace K,
      ∃ M : WD E (LocalWeil v.Comp),
        (M.map (b.ι.comp (algebraMap E (AlgClosure ℚ)))).Iso (V.wd v) ∧
        ∀ {c : TraceMember F}, a.Agrees c → ∀ {W}, c.Label f W → V.SameTrace b.ι W c.ι →
          (M.map (c.ι.comp (algebraMap E (AlgClosure ℚ)))).Iso (W.wd v)

end OAI.NumberTheory.Langlands.WeightMonodromy

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep

/-- Theorem B with variable coefficient prime. -/
class ExactLocalCompatibility [PeriodRings] [LocalWDData] : Prop where
  criterion {F : Type} [Field F] [NumberField F] (a : TraceMember F) :
    a.X.Geometric ↔ a.X.Arithmetic a.ι
  main {F : Type} [Field F] [NumberField F] (a : TraceMember F) :
    a.X.Geometric →
    ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧ Compatible a E

end OAI.NumberTheory.Langlands.WeightMonodromy
