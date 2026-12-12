module

public import OAI.NumberTheory.Transcendence.Groups.Group.Model
public import OAI.NumberTheory.Transcendence.MumfordTate.F.Class
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Cr
public import Mathlib.RingTheory.KrullDimension.Basic


@[expose] public section
namespace OAI.NumberTheory.Transcendence.Groups.RSys

open MumfordTate Matrix Arith.Local Deep

variable {n : Type} [DecidableEq n] [Fintype n]
variable {K : IntermediateField ℚ ℂ}

def modelAt (F : Type) [Field F] [Algebra F ℂ]
    (s : Set (GL n ℂ)) {E : Type} [Field E] (i : F →+* E) : Set (GL n E) :=
  letI := i.toAlgebra
  modelPoints F s E

/-- Right torsor of the model of a group. -/
def IsModelTorsor (s : Set (GL n ℂ)) (K : IntermediateField ℚ ℂ)
    (H : Subgroup (GL n ℂ)) : Prop :=
  (modelPoints K s ℂ).Nonempty ∧
  ∀ (A : Type) [CommRing A] [Algebra ℚ A] [Algebra K A]
    (x : GL n A), x ∈ modelPoints K s A →
      ∀ g : GL n A, x * g ∈ modelPoints K s A ↔ g ∈ modelPoints ℚ H A

variable (X : Sys K n)

/-- A common finite quotient indexes the components. -/
def ComponentQuotient : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G)
    (π : X.group →* G) (ρ : GK K →* G),
    Function.Surjective π ∧ Function.Surjective ρ ∧
      (∀ x y : X.group, π x = π y ↔ y.val ∈ X.componentOf x) ∧
      ∀ ℓ σ, ρ σ = π ⟨X.rho ℓ σ, X.rho_mem_group ℓ σ⟩

/-- The rational class assertion applied to the local matrices and
transport points. Parameter `L` is the field specifying place
compatibility and the torsor; here carried along with the
corresponding embeddings into the algebraic closure of the p-adics. -/
def LocalClass (p : Nat.Primes) (ι : qbar →+* Qpbar p)
    (L : IntermediateField ℚ ℂ) (embed : (qbar →+* Qpbar p) → (L →+* Qpbar p))
    (H : Subgroup (GL n ℂ)) : Prop :=
  ∃ s : Set (GL n ℂ), s ⊆ X.group ∧ RationalOrbit H s ∧
  ∀ κ, SamePlace L ι κ →
    (∀ ℓ, ℓ ≠ p → ∀ σ, IsGeoFrobK K κ σ →
        ssPart (X.rhoAdic ℓ σ) ∈ modelPoints ℚ s ℚ_[ℓ]) ∧
    (modelAt L {X.P} (embed κ)).Nonempty ∧
    ∃ a : GL n (localField K κ), a.val = X.crLocal p κ ∧
      let b := GeneralLinearGroup.map (algebraMap _ (Qpbar p)) a
      ∀ q ∈ modelAt L {X.P} (embed κ),
        q⁻¹ * b * q ∈ modelPoints ℚ X.group _ ∧ ssPart (q⁻¹ * b * q) ∈ modelPoints ℚ s _

open Filter

structure NativeResults [NumberField K] : Prop where
  monodromy (ℓ : Nat.Primes) (f : MvPolynomial (Bool × n × n) ℚ_[ℓ]) :
    (∀ σ, MvPolynomial.aeval (glEntries (X.rhoAdic ℓ σ)) f = 0) ↔
      f ∈ Ideal.map (MvPolynomial.map (algebraMap ℚ ℚ_[ℓ])) (GLRelations ℚ X.group)
  components : X.ComponentQuotient
  purity {M} : X.HasMHS RI.hod M → ∀ w, X.PureWeight RI.hod w ↔
    M.W (w - 1) = ⊥ ∧ M.W w = ⊤
  dimensionMT : ringKrullDim (modelCoords ℚ (X.mt RI.hod : Set (GL n ℂ))) =
    (zdim (X.mt RI.hod : Set (GL n ℂ)) : ℕ)
  torsor : IsModelTorsor {X.P} K X.group
  component_torsor : IsModelTorsor {X.P} qbar (X.mt RI.hod)
  pPeriod (p : Nat.Primes) (ι) : X.ppD p ι ∈ modelAt qbar {X.P} ((algebraMap (Qpbar p) _).comp ι)
  frobenius : ∀ᶠ p in cofinite, ∀ ι,
    X.LocalClass p ι K (emb K) X.group ∧ X.LocalClass p ι qbar id (X.mt RI.hod)

/-- Corroboration: reading the group assertions over the natural fields. -/
def NativeTheorem : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (n : Type) [DecidableEq n] [Fintype n]
    (X : Sys K n),
    X.IsDeRham →
    (∀ᶠ p in cofinite, ∀ ι, X.Crystalline p ι) →
    X.ComparisonResults → X.FrobeniusClasses pPhi →
    X.NativeResults

end OAI.NumberTheory.Transcendence.Groups.RSys
