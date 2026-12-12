module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Port
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Bounds
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixLaws

/-!
# Common cost wrappers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {t : ℝ} (f : ValuationType) (P : f.Price t) (L : Layout Plane X)

theorem cost_pos {x} (hx : x ≠ 0) : 0 < f.cost P L x := by
  cases f with
  | arch => exact Thermal.pos P L hx
  | frost => exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.pos P L hx

theorem cost_zero : f.cost P L 0 = 0 := by
  cases f with
  | arch => exact Thermal.zero ..
  | frost => exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.zero ..

theorem cost_nonneg (x) : 0 ≤ f.cost P L x := by
  by_cases hx : x = 0
  · simp [hx,cost_zero]
  · exact (cost_pos f P L hx).le

include P in
theorem cost_tpos : 0 < t := by
  cases f with
  | arch => exact Thermal.tpos P
  | frost => exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.tpos P

theorem cost_smul (x) (a : ℂ) :
    f.cost P L (a • x) = f.v a ^ t * f.cost P L x := by
  cases f with
  | arch => exact Thermal.smul ..
  | frost => exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.smul ..

theorem cost_mask {m : X → ℂ} {b : ℝ} (hm : L.Pure m)
    (hb : ∀ i, f.v (m i) ≤ b) (x : X → ℂ) :
    f.cost P L (fun i => m i * x i) ≤ b ^ t * f.cost P L x := by
  cases f with
  | arch => exact Thermal.mask_bound P hm hb x
  | frost => exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.mask_bound P hm hb x

variable {L}

theorem cost_equiv {M : Layout Plane Y} {e : X ≃ Y} (he : L.Local M e) (y : Y → ℂ) :
    f.cost P L (y ∘ e) = f.cost P M y := by
  cases f with
  | arch => exact Thermal.equiv P he y
  | frost => exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.equiv P he y

theorem cost_log_prod {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (L : ∀ i, Layout Plane (A i))
    {x : ∀ i, A i → ℂ} (hx : ∀ i, x i ≠ 0) :
    Real.log (f.cost P (Layout.pi L) (tpi x)) = ∑ i, Real.log (f.cost P (L i) (x i)) := by
  cases f with
  | arch => exact Thermal.log_prod P L hx
  | frost => exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.log_prod P L hx

theorem cost_sum {I : Type} [Fintype I] {s : Finset Plane}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (x : I → X → ℂ) :
    f.cost P L (∑ i, x i) ^ (Flat.width s + t)⁻¹ ≤
      ∑ i, f.cost P L (x i) ^ (Flat.width s + t)⁻¹ := by
  have ht := cost_tpos f P
  cases f with
  | arch => exact Thermal.sum P hs hL x
  | frost => exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.sum P hs hL (add_pos_of_nonneg_of_pos
      (OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.width_nonneg s) ht) (le_add_of_nonneg_right ht.le) x

end OAI.NumberTheory.Transcendence.VolumeComparison
