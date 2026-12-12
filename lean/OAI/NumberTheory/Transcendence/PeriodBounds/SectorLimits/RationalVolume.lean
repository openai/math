module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.LocalPrices
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume

/-!
## Rational scored volume

Hub limit. Use rational entries so there is no dependence on the local
embedding. Version at Match price only depends on agreement of prices on
rational tensors.

Column rescaling adapts OAI.NumberTheory.Transcendence.PeriodRelations.Score.ColdLimit (`thaw`).
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped Classical

open OAI.NumberTheory.Transcendence.Schanuel.Presentation ExactCosts Arith
attribute [local instance] Arith.primes_fact

def silver : ℂ → ℚ := Function.invFun ((↑) : ℚ → ℂ)

lemma silver_rat (x : ℚ) : silver x = x :=
  Function.leftInverse_invFun Rat.cast_injective x

variable {X : Type} (g : Gen X)

def rationalTensor : X × g.portLayout.port → ℚ :=
  silver ∘ vec g.mat

abbrev tray (d : g.portLayout.port → ℂ) (hn : ∀ j, d j ≠ 0) : Gen X where
  portLayout := g.portLayout
  mat := Matrix.of fun i j => d j * g.mat i j
  surj u := by
    obtain ⟨w, rfl⟩ := g.surj u
    refine ⟨fun j => (d j)⁻¹ * w j, ?_⟩
    ext x
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    rw [Matrix.of_apply, mul_mul_mul_comm, mul_inv_cancel₀ (hn j), one_mul]

def halfstep (v : RPlace) (t : ℝ) : ℝ := if v = none then t/2 else 0

variable [Fintype X] [Nonempty X] (s : g.portLayout.port → ℝ) (side : Side)
variable {v : RPlace} {t : ℝ}

def heatAt (P : Warm v t) (h : ℝ) : ℝ :=
  bid P (g.portLayout.scene (side.hub h) X) (fun i => rationalTensor g i)
    (fun z => s z.2) -
  (h + halfstep v t) * Real.log (Fintype.card X)

def heat (P : Warm v t) : ℝ :=
  ⨅ h, heatAt g s side P h

end OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits
