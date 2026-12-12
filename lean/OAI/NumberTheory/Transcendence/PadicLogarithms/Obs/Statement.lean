module

public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Copying obstructions (statements)

P5 obs:complex and obs:finite, as standalone results on chains.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Obs

open Arith Real NumberField

structure Format where
  U : ℕ
  n : ℕ
  d : ℕ
  stations : 0 < n
  data : 2 ≤ d
  size : n + logb 2 d ≤ U / (2 : ℝ)

abbrev Bit := Fin 2

namespace Format

variable (f : Format)

abbrev Word := Fin f.n → Bit
abbrev End := f.Word × Fin f.d
/-- Indices in order input, output, station bits. -/
abbrev Entry := f.End × f.End × f.Word
def t := f.U ^ 100
abbrev Raw := Fin f.t → f.Entry

def copy : f.Entry → ℂ
  | ((y,i),(y',i'),z) => if y = z ∧ y' = z ∧ i = i' then 1 else 0

end Format

variable {f : Format}

section Model

variable {S : Type} [Fintype S]

/-- Output entries of a chain by direct contraction. -/
def chain (L : Matrix S f.End ℂ) (R : Matrix f.End S ℂ)
    (A : Fin f.n → Bit → Matrix S S ℂ) (x : f.Entry) : ℂ :=
  ∑ s : Fin (f.n + 1) → S, L (s 0) x.1 * R x.2.1 (s (Fin.last _)) *
    ∏ j : Fin f.n, A j (x.2.2 j) (s j.succ) (s j.castSucc)

/-- The state window: active alphabet, inactive alphabet, spin. -/
structure Box (f : Format) where
  a : ℕ
  i : ℕ
  h : ℕ
  active : 0 < a
  inactive : 0 < i
  spin : 0 < h
  size : logb 2 (a*i*h : ℝ) ≤ f.n + logb 2 f.d + 1 / (f.U : ℝ) ^ 500
  saving : 500 * logb 2 f.U ≤ f.n - logb 2 a - 2 * logb 2 h

abbrev Box.State (b : Box f) := (Fin b.a × Fin b.i) × Fin b.h

def block (b : Box f) (B : Fin b.a → Matrix (Fin b.h) (Fin b.h) ℂ) :
    Matrix b.State b.State ℂ :=
  Matrix.of fun y x => if y.1 = x.1 then B x.1.1 y.2 x.2 else 0

def Compressed (Z : f.Entry → ℂ) : Prop :=
  ∃ (b : Box f) (L : Matrix b.State f.End ℂ) (R : Matrix f.End b.State ℂ)
    (B : Fin f.n → Bit → Fin b.a → Matrix (Fin b.h) (Fin b.h) ℂ)
    (E : Fin f.n → Bit → Matrix b.State b.State ℂ),
    (∀ j z, ((E j z).rank : ℝ) ≤ b.a * b.i * b.h / (f.U : ℝ) ^ 500) ∧
      Z = chain L R (fun j z => block b (B j z) + E j z)

end Model

def Fits (Z : f.Entry → ℂ) (P : ℝ) : Prop :=
  ∃ Z', Compressed Z' ∧ ∀ x, ‖Z x - Z' x‖ ≤ (2 : ℝ)^(-P)

variable {K : Type} [Field K] [NumberField K]

/-- Joint denominator ideal. -/
def denom {I : Type} (z : I → K) : Ideal (𝓞 K) where
  carrier := {a | ∀ i, IsIntegral ℤ ((a : K) * z i)}
  zero_mem' := fun _ => by simp [isIntegral_zero]
  add_mem' := fun {a b} ha hb i => by
    simpa [add_mul] using (ha i).add (hb i)
  smul_mem' := fun c a ha i => by
    change IsIntegral ℤ (((c*a : 𝓞 K) : K) * z i)
    simpa [mul_assoc] using (show IsIntegral ℤ (c : K) from c.2).mul (ha i)

theorem denom_ne_bot {I : Type} [Finite I] (z : I → K) : denom z ≠ ⊥ := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) z
  have hm : b.val ∈ denom z := by
    intro i
    obtain ⟨x, hx⟩ := hb i
    change (x : K) = (b.val : K) * z i at hx
    rw [← hx]
    exact x.prop
  exact fun h => (nonZeroDivisors.ne_zero b.prop) (Ideal.mem_bot.mp (h ▸ hm))

/-- Heights in bits, normalized. -/
structure Height {I : Type} (z : I → K) (H : ℝ) : Prop where
  house (σ : K →+* ℂ) (i : I) : ‖σ (z i)‖ ≤ (2 : ℝ)^H
  clears : logb 2 (Ideal.absNorm (denom z)) / Module.finrank ℚ K ≤ H

def Reference (T : f.Entry → K) : Prop :=
  ∃ σ : K →+* ℂ, Real.sqrt (∑ x, ‖σ (T x) - f.copy x‖ ^ 2) ≤
    Real.sqrt (∑ x, ‖f.copy x‖ ^ 2) / (f.U : ℝ)^500

/-- Approximation hypothesis at a finite place. `P`: local precision.
`N`: sample count bound in bits. `H`, `Q`: height bound and model precision
for samples. -/
def Interpolates (v : Place K) (T : f.Entry → K) (P N H Q : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (Z : J → f.Entry → K) (c : J → v.Completion),
    (Fintype.card J : ℝ) ≤ (2 : ℝ)^N ∧
    (∀ j, Height (Z j) H ∧ ∀ σ : K →+* ℂ, Fits (σ ∘ Z j) Q) ∧
    ∀ w : f.Raw,
      ‖(∏ l, algebraMap K v.Completion (T (w l))) -
        ∑ j, c j * ∏ l, algebraMap K v.Completion (Z j (w l))‖ ≤ (2 : ℝ)^(-P)

def Good (v : Place K) (T : f.Entry → K) (P N H Q : ℝ) : Prop :=
  (∃ σ : K →+* ℂ, (∀ x, ‖σ x‖ = v.abv x) ∧ v.IsInf ∧ Fits (σ ∘ T) P) ∨
    (¬ v.IsInf ∧ Interpolates v T P N H Q)

def U (k m : ℕ) := ⌈logb 2 m ^ (10 * k)⌉₊

def R (m : ℕ) := (2 : ℝ)^(logb 2 (logb 2 m) ^ 2)

/-- Both arithmetic obstructions; even mixtures of places.
`C` is an arbitrary fixed positive exponent in the height and count
bounds; all estimates are uniform. -/
def Obstruction : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    ∀ (a : ℝ), 0 < a → ∀ C : ℝ, 0 < C →
    ∃ C₀ > (0 : ℝ), ∃ Cstar > (0 : ℝ), ∃ M : ℕ,
    ∀ m : ℕ, M ≤ m → ∀ D : ℝ, R m ^ C₀ ≤ D →
    ∀ f : Format, f.U = U k m →
    ∀ (K : Type) [Field K] [NumberField K] (T : f.Entry → K),
    let P := m * D ^ (2*a)
    Height T (m * R m ^ C) → Reference T →
    ∀ S : Finset (Place K),
      (∀ v ∈ S, Good v T P (C * f.U) (P * R m ^ C) (P * R m ^ Cstar)) →
      ∑ v ∈ S, v.weight < D ^ (-a)

end OAI.NumberTheory.Transcendence.PadicLogarithms.Obs
