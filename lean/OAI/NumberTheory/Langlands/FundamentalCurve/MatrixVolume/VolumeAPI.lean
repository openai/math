module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Laws

/-!
# Matrix volume consequences

The main laws used downstream are integrality and the slot-spreading
formula.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ : Type}

open Classical in
def inverse [Fintype ι] (D : Sq n ι) : Sq n ι :=
  flat.symm (flat D)⁻¹

open Classical in
def determinant [Fintype ι] (D : Sq n ι) : ℝ :=
  (flat D).det.re

def Pos (D : Sq n ι) : Prop := (flat D).PosDef

/-- Vertex indices replacing spread slots. -/
abbrev Copies (N : κ → ℕ) := (j : κ) × Fin (N j)

open Classical in
/-- Expanded matrix, `D` old, `B` couplings and `C` residual.
Each new vertex starts with diagonal `I/a`. Then add the
`B` and `C-I` contributions divided by square roots of copy counts
at every new index.
-/
def expand (a : ℝ) (N : κ → ℕ) (D : Sq n ι) (B : Rect n ι κ)
    (C : Sq n κ) : Sq n (ι ⊕ Copies N) :=
  attach D (of fun i j => (Real.sqrt (N j.1))⁻¹ • B i j.1)
    (base a _ + of fun i j =>
      (Real.sqrt (N i.1) * Real.sqrt (N j.1))⁻¹ • (C - 1) i.1 j.1)

open Classical in
def Volume.slot (V : Volume n) (a : ℝ) [Fintype κ]
    (D : Sq n ι) (B : Rect n ι κ) (C : Sq n κ) : ℝ :=
  if Pos C then
    (determinant C) ^ (a / n) * V.v (D - B * inverse C * Bᴴ)
  else 0

variable (A : StarSubalgebra ℝ (Mat n)) (a : ℝ) (V : Volume n)

/-- Integrality of scaled trace on projections. Kept separate since full
spread isn't required. -/
def IntegralTrace : Prop :=
  ∀ p : Mat n, p ∈ A → star p = p → p * p = p → ∃ k : ℕ, a * theta p = k

structure Spreading : Prop where
  limit {ι κ : Type} [Fintype ι] [Fintype κ] {S : Type} {l : Filter S}
      {D : Sq n ι} {B : Rect n ι κ} {C : Sq n κ}
      {d : S → Sq n ι} {b : S → Rect n ι κ} {c : S → Sq n κ} {N : S → κ → ℕ}
      (h : ∀ᶠ s in l, Herm A (attach (d s) (b s) (c s)))
      (hd : Tendsto d l (𝓝 D)) (hb : Tendsto b l (𝓝 B)) (hc : Tendsto c l (𝓝 C))
      (hN : ∀ j, Tendsto (fun s => N s j) l atTop) :
    Tendsto (fun s => V.v (expand a (N s) (d s) (b s) (c s))) l
      (𝓝 (V.slot a D B C))
  lipschitz {ι κ : Type} [Fintype ι] [Fintype κ] :
    LocallyLipschitzOn
      {t : Sq n ι × Rect n ι κ × Sq n κ | Herm A (attach t.1 t.2.1 t.2.2)}
      (fun t => V.slot a t.1 t.2.1 t.2.2)

class IntegralityTheorem : Prop where
  result {n : ℕ} {A : StarSubalgebra ℝ (Mat n)} {a : ℝ} {V : Volume n} :
    Laws A a V → IntegralTrace A a

class SpreadTheorem : Prop where
  result {n : ℕ} {A : StarSubalgebra ℝ (Mat n)} {a : ℝ} {V : Volume n} :
    Laws A a V → Spreading A a V

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
