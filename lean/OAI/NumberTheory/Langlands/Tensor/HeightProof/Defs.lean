module

public import OAI.NumberTheory.Langlands.Tensor.Height
public import OAI.NumberTheory.Langlands.Tensor.Modular
public import OAI.NumberTheory.Langlands.Tensor.SpectrumAPI

/-!
# Height argument: internal data

* Side costs: the same arithmetic budget at each place on the
  specified side in a finite exceptional set of places (stage).
* Menu: an upper bound trading off spectral price and arithmetic
  cost in a short decomposition of every power.
* Covered: certificate via menus for a Modular comparison.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

inductive Side | fin | inf

variable {X Y K α : Type} [Field K] [NumberField K]

def side : Place K → Side
  | .finite .. => .fin
  | .infinite .. => .inf

structure Stage (K : Type) [Field K] [NumberField K] where
  places : Finset (Place K)
  arch : ∀ v, Place.infinite v ∈ places
  two : ∀ v : FinPlace K, v.toPlace ∉ places → v.toPlace.abv 2 = 1

/-- Same log-Frobenius budget at the archimedean places (`.inf`)
or the exceptional finite places (`.fin`, including all over 2).
Also, zero budget (integrality) elsewhere on that side. -/
def Cost (S : Stage K) (s : Side) (u : α → K) (c : ℝ) : Prop :=
  ∀ v : Place K, side v = s →
    v.tariff.vec u ≤ ↑(if v ∈ S.places then c else 0)

variable {I : Type}

/-- For each power: decomposition into polynomially many terms,
with a common scale rendering all their bits linear cost. The
price-arithmetic tradeoff holds uniformly in scenarios (index i),
and we have this on either side independently. -/
def Ledger (S : Stage K) (σ : I → Price X K) (l : ℝ)
    [Finite α] (F : Format X α) (t : α → K) (b : I → ℝ) : Prop :=
  ∃ (k : ℕ) (h : ℝ), ∀ (n : ℕ) (s : Side),
    ∃ (J : Type) (_ : Fintype J) (u : J → (Fin n → α) → K) (a : J → ℝ),
      Fintype.card J ≤ (n + 1) ^ k ∧
      (∃ d : K, d ≠ 0 ∧ ∀ j x, Modular.Bits (d * u j x) (h * n)) ∧
      tpow t n = ∑ j, u j ∧
      (∀ j, Cost S s (u j) (a j)) ∧
      ∀ i j, (σ i).eval (F.pow n) (u j) + ↑(l * a j) ≤ ↑(n * b i)

def Menu (S : Stage K) (σ : I → Price X K) (l : ℝ)
    (x : Test X K) (b : I → ℝ) : Prop :=
  ∃ (α : Type) (_ : Finite α) (F : Format X α) (t : α → K),
    x = Test.mk F t ∧ Ledger S σ l F t b

noncomputable def value (p : Price X K) (t : Test X K) : ℝ := (p t).unbotD 0

/-- Criterion for Modular D Y. At any demanded precision c, pass to
a larger site space. There, demand reduces to a resource R, which itself
has menu budget better than Y in some price over each spectral point.
-/
def Covered [Finite X] [Nonempty X] (S : Stage K) (w : ℝ) (D Y : Test X K) : Prop :=
  ∀ c : ℝ, 0 < c →
    ∃ (m : ℕ) (Z : Type) (_ : Finite Z) (_ : Nonempty Z) (e : X → Z)
      (R : Test Z K) (σ : spectrum X K w → Price Z K) (l : ℝ),
      0 < m ∧ Modular (Test.relabel e (D ^ m)) R ∧
      (∀ p, (σ p).Law .trivial ∧ (σ p).along e = p.1) ∧
      0 < l ∧
      Menu S σ l R (fun p => m * (value p.1 Y - 1 - l * c))

end OAI.NumberTheory.Langlands.Tensor.HeightProof
