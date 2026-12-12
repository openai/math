module

public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.EngineDefs
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Obs.Product

/-!
# Obstruction for chains (P2 prop:obstruction)

A standalone auxiliary theorem. Single-instance bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Shape

open Engine Real
open scoped ComplexConjugate

structure Form where
  U : ℕ
  m : ℕ
  k : ℕ
  r : ℕ
  d : ℕ
  big : 10^8 ≤ (U : ℝ)
  m_pos : 0 < m
  k_pos : 0 < k
  r_pos : 0 < r
  d_pos : 0 < d
  bound : k + logb 2 m + logb 2 r + logb 2 d ≤ (U : ℝ) / 4

variable (t : Form)

abbrev Form.In (t : Form) := Entry (Fin t.m) t.k

abbrev Form.u (t : Form) : ℝ := t.U

structure Memory where
  c : ℕ
  e : ℕ
  f : ℕ
  c_pos : 0 < c
  e_pos : 0 < e
  f_pos : 0 < f
  size : logb 2 (e * c * f : ℝ) ≤ (logb 2 t.r + logb 2 t.d) + 1 / t.u ^ 500
  saving : 500 * logb 2 t.u ≤ logb 2 t.r - logb 2 e - 2 * logb 2 f

abbrev Memory.State {t : Form} (s : Memory t) :=
  (Fin s.e × Fin s.c) × Fin s.f

def visit {k : ℕ} (sign : Bool) (j : Fin k) : Fin k :=
  if sign then j.rev else j

def block {t : Form} (s : Memory t)
    (B : Fin s.e → Matrix (Fin s.f) (Fin s.f) ℂ) :
    Matrix s.State s.State ℂ :=
  Matrix.of fun y x => if y.1 = x.1 then B x.1.1 y.2 x.2 else 0

def Model (sign : Bool) (Z : t.In → ℂ) : Prop :=
  ∃ (s : Memory t) (L : Matrix s.State (Fin t.m) ℂ) (R : Matrix (Fin t.m) s.State ℂ)
    (B : Fin t.k → Fin 2 → Fin s.e → Matrix (Fin s.f) (Fin s.f) ℂ)
    (E : Fin t.k → Fin 2 → Matrix s.State s.State ℂ),
    (∀ j z, ((E j z).rank : ℝ) ≤ s.e * s.c * s.f / t.u ^ 500) ∧
    ∀ i, Z i =
      let A (j : Fin t.k) :=
        let z := i.2.2 (visit sign j)
        block s (B j z) + E j z
      (PadicLogarithms.Obs.foldOut A R * L) i.2.1 i.1

/-- Data leading to obstruction. -/
structure Pair (K : IntermediateField ℚ ℂ) [NumberField K] where
  H : ℝ
  L : ℝ
  P : ℝ
  Q : ℝ
  δ : ℝ
  one_H : 1 ≤ H
  one_L : 1 ≤ L
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  ref_budget : t.u ^ 10000 * L ≤ P
  save_budget : t.u ^ 10000 * (3*H) ≤ δ * Q
  A : Bool × t.In → K
  height : PadicLogarithms.Obs.Height A H
  ref : t.In → ℂ
  center (sign i) : ‖(A (sign,i) : ℂ) - ref i‖ ≤ (2 : ℝ)^(-P)
  size (i) : ‖ref i‖ ≤ (2 : ℝ)^L
  readout : Readout t.r t.d ref L (1 / t.u ^ 200)
  embeddings : Finset (K →+* ℂ)
  density : δ ≤ embeddings.card / (Module.finrank ℚ K : ℝ)
  fits : ∀ σ ∈ embeddings, ∀ sign,
    ∃ Z, Model t sign Z ∧
      ((∀ i, ‖σ (A (sign,i)) - Z i‖ ≤ (2 : ℝ)^(-Q)) ∨
       ∀ i, ‖conj (σ (A (sign,i))) - Z i‖ ≤ (2 : ℝ)^(-Q))

def ChainObstruction : Prop :=
  ∀ (t : Form) (K : IntermediateField ℚ ℂ) [NumberField K], Pair t K → False

end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Shape
