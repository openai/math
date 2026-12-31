module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Col.Column
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.RankedDegree

/-!
# Buffered degree

Decreasing approximation by column cuts. `Allow` passes on extra
constraints on each such cut individually.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open scoped Ac

open Spindle
variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}

def shadow (c : Col) (y : Sb (c.eval X)) (k : ℝ) (u : Sb X) : ℝ :=
  rk (y ⊓ c.repeatCut u) - k * rk u

open Filter Topology

def Buffer (E : Degree (Sb X))
    (Allow : ∀ c : Col, Sb (c.eval X) → ℝ → Prop) : Prop :=
  ∃ v : ℕ → Sb X → ℝ, Antitone v ∧
    (∀ u, Tendsto (fun n => (v n u : EReal)) atTop (𝓝 (E u))) ∧
    (∀ n, E ⊤ = v n ⊤) ∧
    (∀ n, ∃ c y k, v n = shadow c y k ∧ Allow c y k)
