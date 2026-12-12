module

public import OAI.NumberTheory.Transcendence.Eff.ExternalDefs
public import Mathlib.Computability.Partrec
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# External formats for algorithm inputs and outputs

The specification language of this directory. A `Format` is just a spec for a number.
See `Algorithm` for specifications of ordinary (partial recursive) algorithms.
Uses no effectiveness task specifications; those are bridged to separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

open Encodable

/-- Numbering a finite index set from 0. Products use row-major order. -/
structure Label (ι : Type*) where
  n : ℕ
  equiv : ι ≃ Fin n

variable {ι σ : Type*}

def Label.fin (n : ℕ) : Label (Fin n) := ⟨n, .refl _⟩
def Label.unit : Label Unit := ⟨1, .ofUnique ..⟩
def Label.bool : Label Bool := ⟨2, finTwoEquiv.symm⟩

def Label.sum (l : Label ι) (m : Label σ) : Label (ι ⊕ σ) :=
  ⟨l.n + m.n, (l.equiv.sumCongr m.equiv).trans finSumFinEquiv⟩

def Label.prod (l : Label ι) (m : Label σ) : Label (ι × σ) :=
  ⟨l.n * m.n, (l.equiv.prodCongr m.equiv).trans finProdFinEquiv⟩

def Label.sigma (l : Label ι) (m : Label σ) : Label (Σ _ : ι, σ) :=
  ⟨_, (Equiv.sigmaEquivProd ι σ).trans (l.prod m).equiv⟩

structure Format where
  accepts : ℕ → Prop

def Format.Admits (p : Format) : Prop := ∃ n, p.accepts n

/-- One program from natural numbers to natural numbers conducts the conversion
from input to output formats uniformly. On an input meeting multiple descriptions,
it must halt with output consistent with **every** one. -/
def Algorithm {X : Sort*} (p q : X → Format) : Prop :=
  ∃ f, Partrec f ∧ ∀ x i, (p x).accepts i → ∃ o ∈ f i, (q x).accepts o

/-- Either require a side condition, or certify it. -/
def require (p : Prop) (f : Format) : Format := ⟨fun n => p ∧ f.accepts n⟩

/-- Format for some x. -/
def provide {α : Sort*} (f : α → Format) : Format := ⟨fun n => ∃ x, (f x).accepts n⟩

def Format.pair (p q : Format) : Format :=
  ⟨fun n => p.accepts n.unpair.1 ∧ q.accepts n.unpair.2⟩

scoped infixr:35 " ∧ₙ " => Format.pair

def Format.nat (n : ℕ) : Format := ⟨(· = n)⟩

open scoped Classical in
/-- If false give 0. If true give (1, payload); pairing(0, 0) = 0. -/
def conditional (p : Prop) (f : Format) : Format :=
  if p then .nat 1 ∧ₙ f else .nat 0

def Format.standard {α : Type*} [Encodable α] (x : α) : Format := .nat (encode x)
def Format.int (i : ℤ) : Format := .standard i
def Format.bool (b : Bool) : Format := .nat b.toNat
def Label.index (l : Label ι) (i : ι) : Format := .nat (l.equiv i).val

/-- A list giving payloads in order. -/
def table (l : Label ι) (entries : ι → Format) : Format :=
  ⟨fun a =>
    ∃ v : ι → ℕ, (∀ i, (entries i).accepts (v i)) ∧
      a = encode (List.ofFn (v ∘ l.equiv.symm))⟩

def Format.list {α : Type*} (payload : α → Format) (xs : List α) : Format :=
  table (.fin xs.length) fun i => payload (xs.get i)

def Format.pairs {α β : Type*} (p : α → Format) (q : β → Format) (x : α × β) : Format :=
  p x.1 ∧ₙ q x.2

def Format.vec {α : Type*} (l : Label ι) (p : α → Format) (v : ι → α) : Format :=
  table l fun i => p (v i)

def Format.matrix {α : Type*} (l : Label ι) (m : Label σ)
    (p : α → Format) (b : Matrix ι σ α) : Format :=
  .vec l (.vec m p) b

def Format.rat (x : ℚ) : Format :=
  provide fun z : RatCode => require (decodeRat z = x) (.standard z)

def Format.alg (x : ℂ) : Format :=
  provide fun z : ComplexCode => require ((decodeComplex z : ℂ) = x) (.standard z)

/-- Number field element. -/
def Format.coeff {K : IntermediateField ℚ ℂ} (x : K) : Format := .alg x

/-- List of generators. -/
def Format.field (K : IntermediateField ℚ ℂ) : Format :=
  provide fun l : List qbar =>
    require (K = IntermediateField.adjoin ℚ (Subtype.val '' {x | x ∈ l})) (.list .coeff l)

open MvPolynomial in
/-- List of (list of variable indices, coefficient). Sum of terms.
Repeat variable indices for powers. -/
def Format.poly {R : Type*} [CommSemiring R] (l : Label ι) (cf : R → Format)
    (p : MvPolynomial ι R) : Format :=
  provide fun ts : List (List ι × R) =>
    require ((ts.map fun t => C t.2 * (t.1.map X).prod).sum = p) (.list (.pairs (.list l.index) cf) ts)

end OAI.NumberTheory.Transcendence.Effective.Codec
