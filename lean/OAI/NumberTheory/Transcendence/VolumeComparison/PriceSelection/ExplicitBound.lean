module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.Basic
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.SeriesInterpolation

/-!
# An explicit receipt

Proof shared by TensorSeries (ultimately just needs limit inequality there)
and Dandelion reprise (wants explicit finite inequality).
Consolidates the arguments in TensorSeries.Hoist and PriceSelection.Stencil.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds ExactCosts Puiseux Arith MatrixApprox

variable {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}
variable {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
variable {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
variable {v : RPlace} {t : ℝ} {W : J → ℝ}

attribute [local instance] primes_fact

-- As cost_equiv
theorem repriced {Y : Type} [Fintype Y] [Nonempty Y] (P : Warm v t)
    {L : Layout Plane X} {G : Layout Plane Y} {g : X ≃ Y}
    (h : L.Local G g) (z : Y → completedAt v) :
    P.log L (z ∘ g) = P.log G z := by
  unfold Warm.log
  congr 1
  cases v
  · exact Thermal.equiv P h z
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.equiv P h z

/-- Price upper bound on the given torus ⇒ sharp interpolation there. -/
theorem sharpen [Listen] (T : TensorSeries M X i d S s C)
    (σ : F →+* completedAt v) (P : Warm v t) (h : ℝ)
    (hw : ∀ j, s.h v (σ.comp i) j < W j)
    {x} (hx : ∀ j, ‖x j‖ = rad e W j)
    {B : ℝ}
    (upper : ∀ u : J → completedAt v, (∀ j, ‖u j‖ = 1) →
      P.ρ (berth M X h) (fun a => eval σ (x * u) (vec T.board a)) ≤ Real.exp B)
    {l b} (hb : vec (T.crest l b) ≠ 0) :
    P.log (TensorSeries.scene M X l h) (σ ∘ vec (T.crest l b)) - t * depth e W b ≤
      l * B + inkLossAux (berth M X h) v t * Real.log (l + 1) := by
  have ne j := norm_pos_iff.mp ((rad_pos ..).trans_eq (hx j).symm)
  have ha : AbsoluteM σ x T.board :=
    let bound := T.high v σ
    bound.bulk.guard.absolute bound.pole ⟨fun j => (hx j).le, fun j _ => hx j⟩ hw
  let c a := (tpow (vec T.board) l a).coeff b
  have hc : c ≠ 0 := fun hz => hb (show c ∘ shuffle (Fin l) M X = 0 by rw [hz]; rfl)
  have g := Listen.sharp P _ σ (vec T.board) x ne (fun a => ha a.1 a.2) B upper l b hc
  rw [norm_mon e hx, Real.log_exp, mul_neg, ← sub_eq_add_neg] at g
  rw [show σ ∘ vec (T.crest l b) = (σ ∘ c) ∘ shuffle (Fin l) M X from rfl,
    repriced P (amp_local _ _ _ _)]
  exact g

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
