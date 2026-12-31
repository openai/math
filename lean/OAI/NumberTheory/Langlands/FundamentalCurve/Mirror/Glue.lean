module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.RawB
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Roots.RootSheet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Raw
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Bill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sleeve

/-!
# Mirror-gluing output

Fields needed of a placard from joined A+B. Includes validity of sleeves
on good grades, width and cell-energy identities. The A slots may be
embedded into a larger test index set J; there are also arbitrary
diagonal shifts on A.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Var
open scoped Ac

open Entangle AlignCal
open scoped Matrix.Norms.Elementwise
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable [Measured C] [LengthComplete C]
variable {S : Stage M N C} {w : Ctx Noise} {σ J : Type} [Fintype σ] [Fintype J]
variable {X : σ → C} {r : Roots S w X}

structure Glued (R : RawB r.sheet J)
    (i : w.pos ↪ J) (q : w.pos → ℝ) (P : Placard X J) : Prop where
  regular : P.Regular ![M.a⁻¹,1]
  reg U : P.chart.reg U ↔ r.Regular U ∧ R.b.reg U
  left a v : P.slope a (probe 0 v) = bill M q ((r.mat a).mean M) 1 (v ∘ i)
  priceA {U} (h : P.chart.reg U) v :
    P.chart.deg U (probe 0 v) = bill M q (r.g U) (rk U) (v ∘ i)
  sleeve {n} {F : FlagChain (Sb (bipro X)) n} (h : P.chart.Good F)
    (hX : 0 < len C (bipro X)) :
    Spindle.Sleeve.Valid ⟨r.sheet, n, F⟩
  widthA {n} {F : FlagChain (Sb (bipro X)) n} (h : P.chart.Good F) v :
    P.chart.gW F (probe 0 v) =
      F.chainFuel r.Regular (fun u => bill M q (r.g u) (rk u) (v ∘ i))

  right a v : P.slope a (probe 1 v) = R.slope a (probe 1 v)
  priceB {U} (h : P.chart.reg U) v :
    P.chart.deg U (probe 1 v) = R.b.deg U (probe 1 v)
  priceD {U} (h : P.chart.reg U) x :
    R.D x U = P.chart.deg U (probeB x)
  cellD (x : J → ℤ) {u v} (h : u ≤ v)
    (hu : P.chart.reg u) (hv : P.chart.reg v) :
    cellFuel P.chart.reg (P.chart.d (probeB x)) h =
      cellFuel (fun w => R.D x w ≠ ⊥) (fun w => (R.D x w).toReal) h

def Glues (S : Stage M N C) : Prop :=
  ∀ {w : Ctx Noise} [Nonempty w.pos] {σ J : Type} [Fintype σ] [Fintype J]
    {X : σ → C} {r : Roots S w X},
    r.Valid → ∀ {R : RawB r.sheet J},
      R.Valid → ∀ (i : w.pos ↪ J) (q : w.pos → ℝ), ∃ P, Glued R i q P
