module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Bill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Album
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Raw

/-! # Joint performances

Engine room API for passing input data through entanglement.

A placement on sheet and token puts the joint Entangle chart in correspondence
with the objects which can later be composed on either side: the Sleeve (A)
and the Album entry (B). At sectors, grades, and down to the grades' energy,
it is a coherent placement. See `LoadAPI` for the result: placements and
calibration seeds load the album to start stopping.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Album

open scoped Ac Matrix.Norms.Elementwise
open Var Mirror Entangle Matrix

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C} [Measured C] [LengthComplete C]
variable {σ ι : Type} [Fintype σ] [Fintype ι] {X : σ → C}

/-- Residual energy on a B plane, normalized. -/
def variance (P : Placard X ι) {n} (F : FlagChain (Sb (bipro X)) n)
    (B : Matrix ι (Fin 2) ℝ) (x : Plane) : ℝ :=
  let y := probe 1 (B *ᵥ x)
  ((P.chart.gW F y).toReal - P.chart.g F y y) / len C (bipro X)

structure Plays (b : Album S) (P : Placard X ι)
    (s : Sheet S (bipro X)) (e : s.ι ≃ σ)
    (slot : s.slot → ι) (q : s.slot → ℝ) : Prop where
  valid : s.Valid
  weight (i) : rk (s.sector i) = len C (X (e i))
  sector (i v) : P.slope (e i) (probe 0 v) = AlignCal.bill M q (s.mean i) 1 (v ∘ slot)
  price {U} : P.chart.reg U → s.reg U → ∀ v,
    P.chart.d (probe 0 v) U = AlignCal.bill M q (s.g U) (rk U) (v ∘ slot)
  sleeve {n} (F : FlagChain (Sb (bipro X)) n) :
    P.chart.Good F → (Sleeve.mk s n F).Valid
  energy {n} (F : FlagChain (Sb (bipro X)) n) :
    P.chart.Good F → ∀ v,
      P.chart.gW F (probe 0 v) =
        F.chainFuel s.reg (fun u => AlignCal.bill M q (s.g u) (rk u) (v ∘ slot))
  ride (B : Matrix ι (Fin 2) ℝ) :
    (∀ i j, ∃ r : ℚ, B i j = r) →
    (∀ i, 0 < len C (X i) → ∀ x, P.slope i (probe 1 (B *ᵥ x)) = 0) →
    ∃ tok : b.Token s,
      (∃ n, ∃ f : Fin n ≃ s.ι, b.rides tok (valid.greedy f) 0 0) ∧
      (∀ {n} (F : FlagChain (Sb (bipro X)) n), P.chart.Good F →
        ∀ t, (∀ i x, diag (t i) x = P.chart.θ F i (probe 1 (B *ᵥ x))) →
         b.rides tok F t (variance P F B))

def PlaysFor (b : Album S) (P : Placard X ι) : Prop :=
  0 < len C (bipro X) → ∃ s e slot q, b.Plays P s e slot q

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Album
