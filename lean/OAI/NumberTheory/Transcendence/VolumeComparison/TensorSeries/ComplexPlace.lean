module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws
import OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.Translations

/-!
# Place and plane

Simple compatibility data at the seam between warm roof prices and
evaluations on thermal planes.

And per-coefficient upper bounds.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds ExactCosts Puiseux Arith MatrixApprox
open Filter Topology

attribute [local instance] primes_fact

structure Dock (v : RPlace) (f : ValuationType) where
  ι : completedAt v →+* f.Top
  norm : ∀ x, ‖ι x‖ = ‖x‖
  price {t : ℝ} : Warm v t → f.Price t
  log {t : ℝ} (P : Warm v t) {X : Type} [Finite X] [Nonempty X]
    (L : Layout Plane X) (x : X → completedAt v) :
    Real.log (f.cost (price P) L (f.down ∘ ι ∘ x)) = P.log L x
  half (t : ℝ) : splash f t = t * (infinity v / 2)

abbrev Dock.air : Dock none .arch where
  ι := RingHom.id _
  norm _ := rfl
  price := id
  log _ _ _ _ _ _ := rfl
  half t := by simp [splash,div_eq_mul_inv]

abbrev Dock.ice [PadicSchanuel.LocalWeights.HasFullValueGroup] (p : Nat.Primes) (box : DenseValueField) (L : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.LocalPriceExtension p.val) :
    Dock p (.frost box) where
  ι := glaze L
  norm := norm_glaze L
  price := L.up
  log P _ _ _ A x := congrArg Real.log (L.eq P A x)
  half t := by simp [splash,infinity]

abbrev Dock.port {J F : Type} [Field F] {v : RPlace} {f : ValuationType}
    (o : Dock v f) (σ : F →+* completedAt v) (z : J → f.Top) : Port J F f :=
  ⟨o.ι.comp σ,z⟩

theorem log_size_le_op {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]
    (v : RPlace) (A : Matrix X Y (completedAt v)) (ha : vec A ≠ 0)
    {b : ℝ} (hc : opNorm v A ≤ Real.exp b) :
    Real.log (size v (vec A)) ≤ infinity v / 2 * breadth X + b := by
  classical
  cases v with
  | none =>
    rw [infinity_none, breadth, one_div_mul_eq_div]
    apply OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.log_frobeniusNorm_le A ha 1
    rw [opNorm_none] at hc
    exact hc
  | some p =>
    refine (Real.log_le_iff_le_exp (size_pos _ ha)).mpr ?_
    simpa [infinity] using! hc

namespace TensorSeries

variable {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}
variable {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
variable {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
variable (T : TensorSeries M X i d S s C)

def cap (_ : TensorSeries M X i d S s C) (l : ℕ) (a : J → ℤ) (v : RPlace) (σ : F →+* completedAt v) : ℝ :=
  infinity v / 2 * breadth (Fin l → X) + l * s.b v (σ.comp i) +
    depth e (s.h v (σ.comp i)) (a + l • s.m)

variable {l : ℕ} {a : J → ℤ}

theorem log_size_le_cap (ha : vec (T.crest l a) ≠ 0) (v : RPlace) (σ : F →+* completedAt v) :
    Real.log (size v (σ ∘ vec (T.crest l a))) ≤ T.cap l a v σ := by
  rw [cap,add_assoc]
  exact log_size_le_op v ((T.crest l a).map σ) (fun hz => ha (funext fun x =>
    σ.injective (by rw [Pi.zero_apply, map_zero]; exact congrFun hz x)))
    ((T.power_high l v σ).bulk.guard a)

theorem cap_upper (B : ConicProfile F) (ha : vec (T.crest l a) ≠ 0)
    {v : RPlace} {σ : F →+* completedAt v} {t : ℝ} (ht : 0 ≤ t)
    {P : Warm v t} (good : PriceBounds B v σ P) (h : ℝ) :
    P.log (scene M X l h) (σ ∘ vec (T.crest l a)) ≤
      B.log (scene M X l h) (vec (T.crest l a)) + t * T.cap l a v σ :=
  (good.log_upper _ _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (T.log_size_le_cap ha v σ) ht))

end TensorSeries
end OAI.NumberTheory.Transcendence.VolumeComparison
