module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Bundle
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic

/-!
# Prices, discrepancies and precision

Logarithms of prices and widths are in base two. The price at zero uses the dummy value zero.
We use upper bounds on nonzero inputs and require nonvanishing for lower bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy

open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

/-! ## Testing log-price bounds -/

section
variable {K E X : Type} [Field K]

/-- Tensor as priced object. -/
abbrev tensorObj [Finite X] (L : Layout E X) (x : X → K) : Obj K E := (Raw.of L x).obj

/-- Log price ≤ c. -/
def Fits (p : Price K E) (x : Obj K E) (c : ℝ) : Prop := x ≠ 0 → p x ≤ c

/-- Binary-selector width. -/
abbrev wid (p : Price K E) (s : Finset E) : ℝ := p.width ((↑) : s → E)

/-- Distortion wrt width on a set of terminals.
The maximum also includes ∅ and singletons (give ratio 0). -/
def distortion (w : Finset E → ℝ) (s : Finset E) (p : Price K E) : ℝ :=
  s.powerset.sup' (Finset.powerset_nonempty _) fun u => wid p u / w u

/-- Cost bound: test in distortion-one units. -/
def Cost (w : Finset E → ℝ) (s : Finset E) (x : Obj K E) (c : ℝ) : Prop :=
  ∀ p, distortion w s p = 1 → Fits p x c

variable [Dist E]

def ShortOn (s : Finset E) (p : Price K E) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ dist a b

/-- Uniform bound (for tensors placed at the terminals):
test with all nonexpansive priced images. -/
def Uniform (s : Finset E) (x : Obj K E) (c : ℝ) : Prop :=
  ∀ p, ShortOn s p → Fits p x c

end

/-! ## The supremum price -/

/-- Priced placements with Euclidean wires. -/
def Spatial (K E : Type) [Field K] [Dist E] := {p : Price K E // p.d = dist}

section
variable {K E : Type} [Field K] [Dist E]

instance : TopologicalSpace (Spatial K E) := by unfold Spatial; infer_instance

instance : MeasurableSpace (Spatial K E) := borel _

instance : BorelSpace (Spatial K E) := ⟨rfl⟩

/-- P_k from OAI.NumberTheory.Transcendence.TensorRate. -/
def P (x : Obj K E) : ℝ := ⨆ p : Spatial K E, p.1 x

end

/-- A modular flat exists. -/
def AdmitsRationalPrice (E : Type) [Dist E] : Prop := ∃ p : Price ℚ E, p.d = dist

/-! ## Grids and errors -/

def Grid {K : Type} [Field K] (d : ℕ) (j : ℤ) (x : K) : Prop :=
  ∃ z : ℤ, x = (d : K)^j * z

/-- `none`: absolute error alone; `some d`:
also allow divisible error, using radix d. -/
abbrev Mode := Option ℕ

def Valid : Mode → Prop
  | none => True
  | some d => 2 ≤ d ∧ Even d

def precisionCost (m : Mode) (h : ℕ) : ℝ :=
  match m with
  | none => 0
  | some _ => Real.logb 2 (2+h)

variable {K X : Type} [RCLike K]

/-- Error with precision q and denominator exponent h. -/
def Noise (m : Mode) (q h : ℕ) (x : K) : Prop :=
  match m with
  | none => ‖x‖ ≤ ((2:ℝ)^q)⁻¹
  | some d => ∃ e : K, ‖e‖ ≤ ((2:ℝ)^q)⁻¹ ∧ Grid d (-(h:ℤ)) e ∧ Grid d q (x-e)

/-- Ideal tensor approximated by a perturbed version. -/
def Near (m : Mode) (q h : ℕ) (x x' : X → K) : Prop :=
  ∀ i, Noise m q h (x i - x' i)

/-! ## A single split and Frobenius accounting -/

def fro (x : X → K) : ℝ := Real.sqrt (∑ᶠ i, ‖x i‖^2)

open scoped ComplexConjugate

def cosine (x y : X → K) : ℝ :=
  ‖∑ᶠ i, conj (x i) * y i‖ / (fro x * fro y)

/-- OAI.NumberTheory.Transcendence.TensorRate Theorem 8.1 split, both cases. `a` may be an upper
bound on the actual α. -/
structure Split (Y Z L G : X → K) (a b : ℝ) : Prop where
  add : Y = Z + L + G
  low : Real.logb 2 (1 + 3 * (fro L / fro Y)) ≤ a
  high : (G = 0 ∧ b = 0) ∨
    ∃ (d B Q : ℕ), Valid (some d) ∧ Q ≠ 0 ∧
      (∀ i, Grid d (-(B:ℤ)) (Z i)) ∧ (∀ i, Grid d Q (G i)) ∧
      b = B / (B + Q : ℝ)
  pos : 0 < 1 - a - b

def entr (x : ℝ) : ℝ := - x * Real.logb 2 x

def entropy (a b : ℝ) : ℝ := entr (1-a-b) + entr a + entr b

end OAI.NumberTheory.Transcendence.TensorRate.Copy
