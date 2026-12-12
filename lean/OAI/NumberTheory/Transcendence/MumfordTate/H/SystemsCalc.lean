module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.Base
public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.E.EtGeo


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H

open Matrix Groups

/-- Main step prior to instantiating geometric systems. -/
def SystemsCalc : Prop :=
  ∀ geo : GeoPred, GeoClosed geo → ComparisonAll geo → E.EtOrbit geo →
    SystemsResults geo

variable {K : IntermediateField ℚ ℂ}

/-- Setup: tensor-closed class of systems with arithmetic comparison and
adelic orbits. -/
structure Good (P : Pred K) : Prop extends RSys.Pred.TensorClosed P where
  compare {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n} (hx : P X) :
    X.ArithmeticComparison
  lattice {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n} (hx : P X) :
    Integralizable (E.et X).T
  orbit {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n} (hx : P X)
    (ρ : GK K →* GL n ZHat) (hρ : ∀ p σ, X.rho p σ = realize ρ p σ) :
    E.OrbitIso ρ

lemma good_of_G_E [NumberField K] {geo : GeoPred}
    (hG : ComparisonAll geo) (hE : E.EtOrbit geo)
    {P : Pred K} (hP : RSys.Pred.TensorClosed P) (hle : P ≤ geo K) : Good P where
  toTensorClosed := hP
  compare hx := (hG _ (hle _ _ _ _ hx)).toArithmeticComparison
  lattice hx := hE.integralizable (E.etGeo_et (hle _ _ _ _ hx))
  orbit hx := hE.orbitIso (E.etGeo_et (hle _ _ _ _ hx))

def GoodFiniteness : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Pred K), Good P → Finiteness P

def GoodIntegralExtensions : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Pred K), Good P → IntegralExtensions P

lemma SystemsCalc.assemblyStep (h : GoodFiniteness) (i : GoodIntegralExtensions) :
    SystemsCalc := by
  intro geo hgeo hG hE
  refine ⟨hgeo.tens, fun X hx => (hG X hx).etale, ?_⟩
  intro K _ P hp hle
  have g := good_of_G_E hG hE hp hle
  exact ⟨h K P g, i K P g⟩

/-- In a given class and coefficients (at a fixed prime) in U. -/
def Restricted (Q : Pred K) (ℓ : Nat.Primes) (U : Submodule ℂ (GK K → ℂ)) : Pred K :=
  fun _ _ _ X => Q X ∧ ∀ i j, (fun σ => (X.rho ℓ σ).val i j) ∈ U

/-- Joint coefficient finiteness step. Contains Faltings finite test. -/
def CoefficientBound : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Pred K), Good P →
    ∀ (ℓ : Nat.Primes) (S : Ramification K) (Θ : Traces K ℓ) (N : ℕ),
      ∃ U : Submodule ℂ (GK K → ℂ), FiniteDimensional ℂ U ∧
        ∀ {n : Type} [DecidableEq n] [Fintype n], Fintype.card n ≤ N →
          ∀ {X : Sys K n}, Bounded P ℓ S Θ X → Restricted (T P ℓ S) ℓ U X

/-- Observable envelope. The row corepresents the Betti-row functor within Q;
we only specify surjectivity here. The last condition ensures full integral
dual orbit. (This will be achieved by scaling.) -/
structure Envelope (Q : Pred K) where
  idx : FI
  obj : Sys K idx
  row : Matrix Unit idx ℂ
  rational : IsRationalPoint ℚ row
  mem : Q obj
  lift {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n} (hx : Q X)
    (r : Matrix Unit n ℂ) (hr : IsRationalPoint ℚ r) :
    ∃ f, X.IsHom obj f ∧ row * f = r
  full (p : Nat.Primes) (s : idx) :
    ∃ (T : Finset (GK K)) (c : GK K → ℤ_[p]),
      ∑ σ ∈ T, Arith.Local.stdEmbInt p.val (c σ) • (row * (obj.rho p σ).val)
        = Matrix.single () s 1

/-- Existence of envelopes by comparison, orbit certificate, observability argument. -/
def Envelopes : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (P : Pred K), Good P →
    ∀ (ℓ : Nat.Primes) (U : Submodule ℂ (GK K → ℂ)), FiniteDimensional ℂ U →
      Nonempty (Envelope (Restricted P ℓ U))

end OAI.NumberTheory.Transcendence.MumfordTate.H
