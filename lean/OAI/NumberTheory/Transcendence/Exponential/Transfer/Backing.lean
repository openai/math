module

public import OAI.NumberTheory.Transcendence.Exponential.Transfer.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Transfer.Backing

open Tensor Tensor.Flat Arith NumberField Filter MeasureTheory
open scoped Classical

/-! ## Notation -/

variable {K : Type} [Field K] [NumberField K]

/-- eq:A-size: local cost, in bits. Applies to finite tuples,
also with infinitely many zeros (e.g. coefficient list). -/
def localBits {I : Type} (y : I → K) (v : Place K) : ℝ :=
  Real.logb 2 (⨆ i : Option I, v.abv (i.elim 1 y))

/-- eq:A-size. -/
def size {I : Type} (y : I → K) : ℝ :=
  (⨆ v : InfinitePlace K, localBits y (.inf v)) +
    ∑ᶠ v : FinPlace K, (Place.fin v).weight * localBits y (.fin v)

/-- Approximation in Frobenius norm to `b` bits. -/
def Approx {I : Type} [Fintype I] (b : ℝ) (U V : I → ℂ) : Prop :=
  ‖WithLp.toLp 2 (U - V)‖ ≤ (2 : ℝ)^(-b)

def Plain (X : Target) (T : X.Index → K) (P : ℝ) : Prop :=
  ∃ ι : K →+* ℂ, Approx (P ^ (1/5:ℝ)) (ι ∘ T) (fun i => X.Y i)

def IntegerTarget (X : Target) (T : X.Index → K) (P B g H₀ : ℝ) : Prop :=
  ∃ Y : X.Index → ℤ,
    Ticket X B (X.cost + 1) (fun i => Y i) ∧
    (∀ i, (2:ℤ)^⌊P ^ (1/10:ℝ)⌋₊ ∣ Y i - X.Y i) ∧
    ‖WithLp.toLp 2 (fun i => (Y i : ℝ))‖ ≤ (2 : ℝ)^H₀ ∧
    ∃ ι : K →+* ℂ, Approx (H₀ / g^4) (ι ∘ T) (fun i => Y i)

/-- Saving `g`, with `Q` bits accuracy, `B` bits ticket coefficient budget. -/
def Saving (X : Target) (B g Q : ℝ) (V : X.Index → ℂ) : Prop :=
  ∃ U, Ticket X B (X.cost - g) U ∧ Approx Q V U

/-! ## Archimedean -/

/-- EP thm:A2, both versions. No sequence of tensors: given admissible
sequences of scales (with `D` budgeting polynomial bounds), the
exclusion eventually holds. -/
def EPArch : Prop :=
  ∀ (J P g : ℕ → ℝ) (D : ℕ),
    Tendsto J atTop atTop → SuperPoly J P → Tendsto g atTop (nhds 0) →
    ∀ᶠ n in atTop,
      let B := J n ^ D
      B⁻¹ ≤ g n →
      ∀ (X : Target), Format X B →
      ∀ (K : Type) [Field K] [NumberField K] (T : X.Index → K)
        (H Q : ℝ), P n ≤ H → size T ≤ H →
      (∀ σ : K →+* ℂ, Ticket X B (X.cost + 1) (σ ∘ T)) →
      (Plain X T (P n) ∨ ∃ H₀ ∈ Set.Icc (P n) H, IntegerTarget X T (P n) B (g n) H₀) →
      ∀ S : Finset (InfinitePlace K),
        let ρ := ∑ v ∈ S, (Place.inf v).weight
        0 < ρ → H / (g n)^4 ≤ ρ * Q →
        (∀ v ∈ S, ∃ σ, InfinitePlace.mk σ = v ∧ Saving X B (g n) Q (σ ∘ T)) →
        False

/-- EI thm:transfer. -/
def EIDiagonal : Prop :=
  ∀ (J P : ℕ → ℝ) (D : ℕ) (ρ : ℝ),
    Tendsto J atTop atTop → Tendsto P atTop atTop →
    SuperPoly J (fun n => Real.logb 2 (P n)) → 0 < ρ →
    ∀ᶠ n in atTop,
      let L := Real.logb 2 (P n)
      let s := J n ^ (1 / 10^8 : ℝ)
      let g := (s ^ 52)⁻¹
      let H := s ^ 5 * (P n * L)
      let Q := s ^ 300 * (P n * L)
      let H₀ := P n * Real.sqrt L
      let B := L ^ D
      ∀ (X : Target), Format X B →
      ∀ (K : Type) [Field K] [NumberField K] (T : X.Index → K),
        IntegerTarget X T (P n) B g H₀ →
        size T ≤ H →
        (∀ σ : K →+* ℂ, Ticket X B (X.cost + 1) (σ ∘ T)) →
        ∀ S : Finset (K →+* ℂ),
          ρ * Nat.card (K →+* ℂ) ≤ S.card →
          (∀ σ ∈ S, Saving X B g Q (σ ∘ T)) →
          False

/-! ## Through finite places -/

/-- EP chart data including expressions for original coordinates,
and domains for sheet tests. -/
structure Parameter (k : Type) [Field k] where
  base : ℕ
  F : Polynomial (MvPolynomial (Fin base) k)
  monic : F.Monic
  d : MvPolynomial (Fin base) k
  n : ℕ
  coords : Fin n → MvPolynomial (Fin base ⊕ Fin 2) k
  center : (k →+* ℂ) → Fin base → ℂ
  radius : (k →+* ℂ) → Fin base → ℝ
  pos : ∀ τ i, 0 < radius τ i

namespace Parameter

variable {k : Type} [Field k] (C : Parameter k)

def domain (τ : k →+* ℂ) : Set (Fin C.base → ℂ) :=
  {a | ∀ i, ‖a i - C.center τ i‖ ≤ C.radius τ i}

section
variable {L : Type} [Field L] (σ : k →+* L) (a : Fin C.base → L) (b : L)

def Sheet : Prop := (C.F.map (MvPolynomial.eval₂Hom σ a)).IsRoot b

def point (i : Fin C.n) : L :=
  MvPolynomial.eval₂ σ (Sum.elim a ![b, (MvPolynomial.eval₂ σ a C.d)⁻¹]) (C.coords i)

/-- Coordinates realized by a chart point. -/
def Realizes (θ : Fin C.n → L) : Prop :=
  ∃ a b, C.Sheet σ a b ∧ MvPolynomial.eval₂ σ a C.d ≠ 0 ∧ θ = C.point σ a b

end

variable {p : ℕ} (u : k →+* K)
  (X : Target) (T : X.Index → K) (P Q B g A : ℝ)

/-- EP thm:A3, inputs (ii)+(iii) at a saving place `v`, with `A` bits.
`G` is F_v. `u` represents inclusion of the ground field in the current
field. The local point need not come by transporting any fixed point. -/
def BothAt (v : PPlace K p) : Prop :=
  let i := algebraMap K v.place.Completion
  ∃ G : X.Index → MvPolynomial (Fin C.n) K,
    (∀ j, ((G j).totalDegree : ℝ) ≤ P) ∧
    size (fun j : X.Index × (Fin C.n →₀ ℕ) => (G j.1).coeff j.2) ≤ Q * B ∧
    (∃ θ, C.Realizes (i.comp u) θ ∧ Close Q (i ∘ T) (MvPolynomial.eval₂ i θ ∘ G)) ∧
    ∀ σ : K →+* ℂ,
      let τ := σ.comp u
      ∃ E ⊆ C.domain τ, NullMeasurableSet E volume ∧ volume (C.domain τ) / 2 ≤ volume E ∧
        ∀ a ∈ E, MvPolynomial.eval₂ τ a C.d ≠ 0 ∧
          ∀ b, C.Sheet τ a b →
            Saving X B g A (MvPolynomial.eval₂ σ (C.point τ a b) ∘ G)

end Parameter

/-- Supplement for using this even if giving a local generic point not
by chart coordinates, but by (injective) evaluation on a coordinate ring.
It suffices to present the chart formulas at function-field level. -/
def ViaGeneric : Prop :=
  ∀ (k : Type) [Field k] (C : Parameter k)
    (R : Type) [CommRing R] [IsDomain R] (u : k →+* R) (x : Fin C.n → R),
    let j := algebraMap R (FractionRing R)
    C.Realizes (j.comp u) (j ∘ x) →
    ∀ (L : Type) [Field L] (σ : R →+* L),
      Function.Injective σ → C.Realizes (σ.comp u) (σ ∘ x)

/-- EP thm:A3. Eventually in the requested sheet accuracy exponent `c`,
then eventually along the sequence, no data exist. -/
def EPFinite : Prop :=
  ViaGeneric ∧
  ∀ (p : ℕ), p.Prime →
    ∀ (k : Type) [Field k] [NumberField k] (C : Parameter k)
      (J P Q g : ℕ → ℝ) (D : ℕ),
      Tendsto J atTop atTop → SuperPoly J P → Tendsto g atTop (nhds 0) →
      SuperPoly J (fun n => Q n / P n) →
      ∀ᶠ c : ℝ in atTop, ∀ᶠ n in atTop,
        let B := J n ^ D
        B⁻¹ ≤ g n →
        ∀ (X : Target), Format X B →
        ∀ (K : Type) [Field K] [NumberField K] (u : k →+* K) (T : X.Index → K),
          size T ≤ P n * B →
          Plain X T (P n) →
          ∀ S : Finset (PPlace K p),
            B⁻¹ ≤ ∑ v ∈ S, v.place.weight →
            (∀ v ∈ S, C.BothAt u X T (P n) (Q n) B (g n) (Q n * J n ^ c) v) →
            False

end OAI.NumberTheory.Transcendence.Exponential.Transfer.Backing
