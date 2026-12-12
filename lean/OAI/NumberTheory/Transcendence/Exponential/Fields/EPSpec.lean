module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Data
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.EP

open IntermediateField NumberField Complex Set
open scoped Real ComplexConjugate

/-! ## Intro -/

/-- CM period monomials (the group C). -/
def C : Set ℂ := {t | t ≠ 0 ∧ mclass t ∈ cmSpace}

/-- EP thm:pair. -/
def PairTheorem : Prop :=
  ∀ (β : ℂ), β ∈ qbar → β ≠ 0 → ∀ u ∈ C, ∀ t ∈ C,
    LinearIndependent ℚ ![mclass (exp β * u), mclass t] →
    AlgebraicIndependent qbar ![exp β * u, t]

/-- The two-variable rational function field over qbar. -/
abbrev Rat2 := FractionRing (MvPolynomial (Fin 2) qbar)

def Z (i : Fin 2) : Rat2 :=
  algebraMap (MvPolynomial (Fin 2) qbar) Rat2 (MvPolynomial.X i)

/-- EP thm:rational, allowing the two periods from C rather than just C₀. -/
def RationalTheorem : Prop :=
  ∀ (β : ℂ), β ∈ qbar → β ≠ 0 → ∀ u ∈ C, ∀ (t : Fin 2 → ℂ), (∀ i, t i ∈ C) →
    ∀ (h : AlgebraicIndependent qbar t) (R : Rat2),
      (h.aevalEquivField R : ℂ) = exp β * u →
      ∃ (c : qbar) (a b : ℤ), c ≠ 0 ∧
        R = algebraMap qbar Rat2 c * Z 0 ^ a * Z 1 ^ b

/-! ## Supports -/

def twisted (β : ℂ) : Set ℂ := {x | ∃ (r : ℚ), ∃ u ∈ C, x = exp (r * β) * u}

open Classical in
/-- Cancellation class by class in every relation. -/
def Cancellation {V : Type} (s : Set ℂ) (f : ℂ → V) : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → ℂ), (∀ i, x i ∈ s) →
    ∀ c : I → qbar, ∑ i, c i • x i = 0 →
      ∀ v : V, ∑ i with f (x i) = v, c i • x i = 0

/-- EP prop:App-support. Stronger: no rank restriction,
the trdeg equality for arbitrary lists in Dβ, also the LI conclusion for
distinct classes. Thus also support cancellation for Laurent polynomial relations
(apply directly to their list of monomials, which is again in Dβ by
closure under multiplication and inversion). -/
structure Support : Prop where
  trdeg_eq (β : ℂ) : β ∈ qbar → ∀ (I : Type) (x : I → ℂ), (∀ i, x i ∈ twisted β) →
    Algebra.trdeg qbar (adjoin qbar (range x)) =
      Module.rank ℚ (Submodule.span ℚ (range (mclass ∘ x)))
  cancellation (β : ℂ) : β ∈ qbar → Cancellation (twisted β) mclass
  li (β : ℂ) : β ∈ qbar → ∀ (I : Type) (x : I → ℂ), (∀ i, x i ∈ twisted β) →
    (LinearIndependent qbar x ↔ Function.Injective (mclass ∘ x))
  mul (β : ℂ) : ∀ x ∈ twisted β, ∀ y ∈ twisted β, x * y ∈ twisted β
  one (β : ℂ) : 1 ∈ twisted β
  inv (β : ℂ) : ∀ x ∈ twisted β, x⁻¹ ∈ twisted β

/-- EP eq:App-lattice, with arbitrary list in place of the two-element list,
no independence needed. -/
def LatticeCriterion : Prop :=
  ∀ (β : ℂ), β ∈ qbar → ∀ u ∈ C,
    ∀ (I : Type) (t : I → ℂ), (∀ i, t i ∈ C) →
      (exp β * u ∈ adjoin qbar (range t) ↔
        mclass (exp β * u) ∈ Submodule.span ℤ (range (mclass ∘ t)))

def laurent {I : Type} (t : I → ℂ) (v : I →₀ ℤ) : ℂ := v.prod fun i a => t i ^ a

/-- EP cor:App-cosets and following example. -/
structure Cosets : Prop where
  cancellation (β : ℂ) : β ∈ qbar → ∀ x ∈ twisted β, ∀ z ∈ twisted β,
    ∀ (I : Type) (t : I → ℂ), (∀ i, t i ∈ C) →
    let L := Submodule.span ℤ (range (mclass ∘ t))
    Cancellation
      {y | y ≠ 0 ∧ (mclass y - mclass x ∈ L ∨ mclass y - mclass z ∈ L)} mclass
  laurent_pair (β : ℂ) : β ∈ qbar → ∀ u ∈ C,
    ∀ (I : Type) (t : I → ℂ), (∀ i, t i ∈ C) → AlgebraicIndependent qbar t →
    (LinearIndependent qbar
        (Sum.elim (laurent t) (fun v => exp β * u * laurent t v)) ↔
      mclass (exp β * u) ∉ Submodule.span ℤ (range (mclass ∘ t)))
  automatic (β : ℂ) : β ∈ qbar → β.im ≠ 0 → ∀ u ∈ C,
    ∀ (I : Type) (t : I → ℂ), (∀ i, t i ∈ C) →
      mclass (exp β * u) ∉ Submodule.span ℤ (range (mclass ∘ t))

/-! ## Labels -/

/-- EP prop:App-labels. Existence plus results for every label extension.
Extensions are unique on cmSpace by `IsLabel.eqOn`. -/
structure Labels : Prop where
  exists_label : ∃ L, IsLabel L
  injective {L} : IsLabel L → InjOn L cmSpace
  conjugation : ∀ x ∈ C, mclass (conj x) = mclass x
  cancellation {L} : IsLabel L → Cancellation C (L ∘ mclass)
  trdeg_eq {L} : IsLabel L → ∀ (I : Type) (x : I → ℂ), (∀ i, x i ∈ C) →
    Algebra.trdeg qbar (adjoin qbar (range x)) =
      Module.rank ℚ (Submodule.span ℚ (range (L ∘ mclass ∘ x)))

/-! ## CM elliptic -/

/-- CM elliptic eigenperiod (dimension-one abelian variety with CM). -/
def EllipticPeriod (t : ℂ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E)
    (D : CMData E) (x : E →+* ℂ), D.A.dim = 1 ∧ D.Eigenperiod x t

/-- EP cor:App-elliptic. -/
def ExpElliptic : Prop :=
  ∀ (β : ℂ), β ∈ qbar → β ≠ 0 →
    ∀ (t : ℂ), EllipticPeriod t → AlgebraicIndependent qbar ![exp β, t]

abbrev PowerIndex := (Fin 2) ⊕ ({m : ℤ // m ≠ 0} × Fin 3)

def powerFamily (β u v : ℂ) : PowerIndex → ℂ :=
  Sum.elim ![1, exp β] (fun (m, i) => (![(π : ℂ), u, v] i : ℂ) ^ m.val)

/-- EP cor:App-powers and determinant. -/
structure Powers : Prop where
  two_embeddings {E : Type} [Field E] [NumberField E] [IsCMField E]
      (D : CMData E) (x y : E →+* ℂ) :
    D.A.dim = 1 → x ≠ y → y = star x
  periods {E : Type} [Field E] [NumberField E] [IsCMField E]
      (D : CMData E) (x : E →+* ℂ) (u v : ℂ) :
    D.A.dim = 1 → D.Eigenperiod x u → D.Eigenperiod (star x) v →
    mclass (u * v) = mclass π ∧ AlgebraicIndependent qbar ![u, v] ∧
    ∀ (β : ℂ), β ∈ qbar → β ≠ 0 → LinearIndependent qbar (powerFamily β u v)

/-! ## Several exponentials -/

def expField (B : Submodule ℚ ℂ) : IntermediateField qbar ℂ :=
  adjoin qbar (exp '' (B : Set ℂ))

def common (B : Submodule ℚ ℂ) : Submodule ℚ ℂ :=
  B ⊓ B.comap (Complex.conjAe.restrictScalars ℚ).toLinearMap

/-- EP prop:App-conjugation. Here and below a nonzero label on C
is equivalently a nonzero class (Labels.injective). -/
structure Conjugation : Prop where
  descent (B : Submodule ℚ ℂ) : (B : Set ℂ) ⊆ qbar → ∀ t ∈ C,
    (IsAlgebraic (expField B) t ↔ IsAlgebraic (expField (common B)) t)
  criterion (B : Submodule ℚ ℂ) : (B : Set ℂ) ⊆ qbar → Module.rank ℚ (common B) ≤ 1 →
    ∀ t ∈ C, mclass t ≠ 0 → ∀ (J : Type) (b : Module.Basis J ℚ B),
    (¬ AlgebraicIndependent qbar (fun j : Option J => Option.elim j t (fun i => exp (b i))) ↔
      ∃ β : ℂ, β ≠ 0 ∧ common B = Submodule.span ℚ {β} ∧
        ¬ LinearIndependent ℚ ![mclass t, mclass (exp β)])

def primesFamily (t : ℂ) : Fin 2 ⊕ Nat.Primes → ℂ :=
  Sum.elim ![exp 1, t] (fun p => exp ((1 + I) * Real.sqrt p.val))

/-- EP ex:App-primes. -/
def PrimesExample : Prop :=
  ∀ t : ℂ, t = π ∨ EllipticPeriod t →
    AlgebraicIndependent qbar (primesFamily t)

/-! ## Gamma values -/

/-- y = fractional part of cyclotomic action of g on x, by the action
on roots of unity. -/
def Cyc (g : GQ) (x y : ℚ) : Prop :=
  y ∈ Ico 0 1 ∧ ∃ z : qbar, (z : ℂ) = exp (2 * π * I * x) ∧
    (g z : ℂ) = exp (2 * π * I * y)

/-- Beta eigenperiod input (and conclusion of the beta argument). -/
def BetaPeriod : Prop :=
  ∀ x y : ℚ, 0 < x → 0 < y → x + y < 1 →
    IsEigenperiod (betaIntegral x y) ∧
      ∀ L, IsLabel L → ∀ g x' y', Cyc g x x' → Cyc g y y' →
        L (mclass (betaIntegral x y)) g = if x' + y' < 1 then 1 else 0

/-- EP eq:App-gamma and extension. -/
structure GammaLabels : Prop where
  cyc (g : GQ) (x : ℚ) : ∃! y, Cyc g x y
  gamma (x : ℚ) : (¬ ∃ n : ℤ, x = n) →
    Gamma x ∈ C ∧ mclass (Gamma x) ≠ 0 ∧
      ∀ L, IsLabel L → ∀ g y, Cyc g x y → L (mclass (Gamma x)) g = 1 - y

/-- At most a single exceptional line (in classes or equivalently labels):
the line of [exp β]. We assert dependence exactly on that line,
and for nonzero classes only if β real. -/
def ExceptionalLine : Prop :=
  ∀ (β : ℂ), β ∈ qbar → β ≠ 0 →
    mclass (exp β) ≠ 0 ∧
      ∀ t ∈ C, mclass t ≠ 0 →
        ((¬ AlgebraicIndependent qbar ![exp β, t]) ↔
          mclass t ∈ Submodule.span ℚ {mclass (exp β)}) ∧
        ((¬ AlgebraicIndependent qbar ![exp β, t]) → β.im = 0)

/-- EP cor:App-gamma. -/
structure GammaApplications : Prop where
  exceptional (β : ℂ) : β ∈ qbar → β ≠ 0 →
    {x : ℚ | x ∈ Ioo 0 1 ∧ ¬ AlgebraicIndependent qbar ![exp β, Gamma x]}.Subsingleton
  relation (β : ℂ) : β ∈ qbar → β ≠ 0 → ∀ x : ℚ, (¬ ∃ n : ℤ, x = n) →
    (¬ AlgebraicIndependent qbar ![exp β, Gamma x]) →
      β.im = 0 ∧ ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ exp β ^ a * Gamma x ^ b ∈ qbar
  trigGamma (b : ℝ) : (b : ℂ) ∈ qbar → b ≠ 0 →
    ∀ x : ℚ, (¬ ∃ n : ℤ, x = n) →
      ∀ s ∈ ({sin b, cos b, tan b} : Set ℂ), AlgebraicIndependent qbar ![s, Gamma x]

/-- EP cor:App-gamma trigonometric conclusion in general. -/
def Trig : Prop :=
  ∀ b : ℝ, (b : ℂ) ∈ qbar → b ≠ 0 → ∀ t ∈ C, mclass t ≠ 0 →
    ∀ s ∈ ({sin b, cos b, tan b} : Set ℂ), AlgebraicIndependent qbar ![s, t]

/-- Numbers following EP cor:App-elliptic. -/
def GammaEllipticExamples : Prop :=
  ∀ t ∈ ({Gamma (1 / 4) ^ 2 / (Real.sqrt π : ℂ), Gamma (1 / 3) ^ 3 / π} : Set ℂ),
    EllipticPeriod t ∧
    ∀ β : ℂ, β ∈ qbar → β ≠ 0 → AlgebraicIndependent qbar ![exp β, t]

end OAI.NumberTheory.Transcendence.Exponential.EP
