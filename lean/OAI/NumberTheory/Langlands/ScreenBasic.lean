module

public import OAI.NumberTheory.Langlands.EN.Screen
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Loss calculus and caps

`tailedResidual` satisfies a triangle inequality when also adding strikes.
We obtain that a guarding screen is tight on capped points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter
open scoped Topology

section TailedResidual

variable {E : Type*} [PseudoMetricSpace E] {X : BTProb}

/-- Root-sum-square of residual distance and BT tail distance. -/
def tailedResidual (f : E → X) (x y : E) (t : ℝ) : ℝ :=
  √(residual f x y ^ 2 + tail₂ (f x) (f y) t ^ 2)

lemma tailedResidual_nonneg (f : E → X) (x y : E) (t : ℝ) :
    0 ≤ tailedResidual f x y t := Real.sqrt_nonneg _

lemma tailedResidual_comm (f : E → X) (x y : E) (t : ℝ) :
    tailedResidual f x y t = tailedResidual f y x t := by
  unfold tailedResidual residual
  rw [tail₂_comm, dist_comm x y, dist_comm (f x)]

lemma tendsto_tailedResidual (f : E → X) (x y : E) :
    Tendsto (tailedResidual f x y) atTop (𝓝 (residual f x y)) := by
  have := (((tendsto_tail₂ (f x) (f y)).pow 2).const_add (residual f x y ^ 2)).sqrt
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (show 0 ≤ residual f x y from
    Real.sqrt_nonneg _)] at this
  exact this

lemma tailedResidual_sq (f : E → X) (x y : E) (t : ℝ) (h : dist (f x) (f y) ≤ dist x y) :
    tailedResidual f x y t ^ 2 =
      dist x y ^ 2 - dist (f x) (f y) ^ 2 + tail₂ (f x) (f y) t ^ 2 := by
  rw [tailedResidual, Real.sq_sqrt (by positivity), residual, Real.sq_sqrt]
  exact sub_nonneg_of_le (pow_le_pow_left₀ dist_nonneg h 2)

namespace HasResidual

variable {f : E → X} (hf : HasResidual f)
include hf

lemma tailedResidual_zero (x y : E) :
    tailedResidual f x y 0 = dist x y := by
  rw [← sq_eq_sq₀ (tailedResidual_nonneg ..) dist_nonneg,
    tailedResidual_sq _ _ _ _ (hf.dist_le ..), tail₂_zero, ← dist_eq_d₂,
    sub_add_cancel]

omit hf in
private lemma minkowski {a b a₁ b₁ a₂ b₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ a₁ + a₂) (k : b ≤ b₁ + b₂) :
    √(a ^ 2 + b ^ 2) ≤ √(a₁ ^ 2 + b₁ ^ 2) + √(a₂ ^ 2 + b₂ ^ 2) := by
  have cs : a₁ * a₂ + b₁ * b₂ ≤ √(a₁ ^ 2 + b₁ ^ 2) * √(a₂ ^ 2 + b₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith only [cs, pow_le_pow_left₀ ha h 2, pow_le_pow_left₀ hb k 2]

lemma tailedResidual_triangle (x y z : E) (s t : ℝ) :
    tailedResidual f x z (s + t) ≤ tailedResidual f x y s + tailedResidual f y z t :=
  minkowski (Real.sqrt_nonneg _) (tail₂_nonneg ..) (hf.triangle ..) (tail₂_triangle ..)

end HasResidual

end TailedResidual

namespace EN.Screen

open Lab

variable {K : LabelKit} {G : Geo K} {A : Lab K} {X : BTProb} (s : Screen G A X)

lemma dist_le (x y) : dist (s.view x) (s.view y) ≤ dist x y :=
  s.hasResidual.dist_le ..

lemma dist_zero_le (x) : dist (s.view x) 0 ≤ dist x 0 := by
  simpa only [s.zero] using s.dist_le x 0

lemma loss_eq_tailedResidual (x t) : s.loss x t = tailedResidual s.view x 0 t := by
  rw [loss, tailedResidual, s.zero]

lemma tendsto_loss (x) : Tendsto (s.loss x) atTop (𝓝 (residual s.view x 0)) := by
  apply (tendsto_tailedResidual s.view x 0).congr
  exact fun _ => (s.loss_eq_tailedResidual ..).symm

lemma residual_eq_zero (x y) :
    residual s.view x y = 0 ↔ dist (s.view x) (s.view y) = dist x y := by
  have h := sub_nonneg_of_le (pow_le_pow_left₀ dist_nonneg (s.dist_le x y) 2)
  rw [residual, Real.sqrt_eq_zero h, sub_eq_zero, sq_eq_sq₀ dist_nonneg dist_nonneg, eq_comm]

lemma tight_iff (x) : s.Tight x ↔ residual s.view x 0 = 0 := by
  rw [s.residual_eq_zero, s.zero]
  rfl

variable {s} {x y : State G A}

lemma Tight.tendsto_loss (hx : s.Tight x) : Tendsto (s.loss x) atTop (𝓝 0) := by
  simpa only [(s.tight_iff _).mp hx] using s.tendsto_loss x

lemma Tight.dist_eq (hx : s.Tight x) (hy : s.Tight y) :
    dist (s.view x) (s.view y) = dist x y := by
  rw [← s.residual_eq_zero]
  have h := s.hasResidual.triangle x 0 y
  have hc : residual s.view 0 y = 0 :=
    (s.residual_eq_zero ..).mpr (by rw [s.zero, dist_comm, dist_comm 0 y]; exact hy)
  rw [hc, add_zero, (s.tight_iff _).mp hx] at h
  exact le_antisymm h (Real.sqrt_nonneg _)

@[ext] lemma ext (s s' : Screen G A X) (h : ∀ x, s.view x = s'.view x) : s = s' := by
  cases s; cases s'; cases (show _ from funext h); rfl

lemma pull_view {B : Lab K} (s : Screen G A X) (e : Gate B A) (x) :
    (s.pull e).view x = s.view (push e x) := rfl

@[simp] lemma pull_refl (s : Screen G A X) : s.pull (.refl _) = s :=
  ext _ _ fun x => by rw [pull_view, push_refl]

variable {B : ALab K} {s : Screen G B.lab X}

lemma Guard.residual_le (hs : Guard B s) (x) (l h : ℝ) :
    residual s.view x 0 ≤
      6 * (disp B (.id _) x (anchor G _ l) + disp B (.id _) (anchor G _ h) x) := by
  have lim := (((hs.anchor_normal l).tight.tendsto_loss.const_add
    (disp B (.id _) x (anchor G _ l) + disp B (.id _) (anchor G _ h) x)).add
    (hs.anchor_normal h).tight.tendsto_loss).const_mul 6
  rw [add_zero, add_zero] at lim
  exact le_of_tendsto_of_tendsto
    ((s.tendsto_loss x).comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 6))) lim
    ((eventually_ge_atTop _).mono fun _ => hs.bound x l h)

lemma Guard.tight (hs : Guard B s) {x : State G B.lab} (hx : Capped B x) :
    s.Tight x := by
  obtain ⟨l, h, cap⟩ := hx
  apply (s.tight_iff _).mpr
  have kl : disp B (.id _) x (anchor G _ l) = 0 := dist_eq_zero.mpr cap.low
  have kh : disp B (.id _) (anchor G _ h) x = 0 := dist_eq_zero.mpr cap.high
  have k := hs.residual_le x l h
  rw [kl, kh, add_zero, mul_zero] at k
  exact le_antisymm k (Real.sqrt_nonneg _)

lemma Solid.to_guard (hs : s.Solid) : Guard B s := by
  simpa only [pull_refl] using hs.guard B (.refl _)

end EN.Screen

end OAI.NumberTheory.Langlands
