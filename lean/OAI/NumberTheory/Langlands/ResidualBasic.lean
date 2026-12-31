module

public import OAI.NumberTheory.Langlands.CAT0ResidualMetric
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.LinearCombination

/-!
# Basic properties of a metric residual
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

theorem residual_nonneg (f : X → Y) (x y : X) : 0 ≤ residual f x y :=
  Real.sqrt_nonneg _

@[simp] theorem residual_self (f : X → Y) (x : X) : residual f x x = 0 := by
  simp [residual]

theorem residual_comm (f : X → Y) (x y : X) : residual f x y = residual f y x := by
  rw [residual, residual, dist_comm x, dist_comm (f x)]

theorem residual_sq_of_le {f : X → Y} {x y : X} (h : dist (f x) (f y) ≤ dist x y) :
    residual f x y ^ 2 = dist x y ^ 2 - dist (f x) (f y) ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg h 2))

namespace HasResidual

variable {f : X → Y}

theorem residual_sq (h : HasResidual f) (x y : X) :
    residual f x y ^ 2 = dist x y ^ 2 - dist (f x) (f y) ^ 2 :=
  residual_sq_of_le (h.dist_le x y)

theorem dist_sq (h : HasResidual f) (x y : X) :
    dist x y ^ 2 = dist (f x) (f y) ^ 2 + residual f x y ^ 2 := by
  rw [h.residual_sq, add_sub_cancel]

theorem residual_eq_zero_iff (h : HasResidual f) (x y : X) :
    residual f x y = 0 ↔ dist (f x) (f y) = dist x y := by
  rw [← sq_eq_zero_iff, h.residual_sq, sub_eq_zero, sq_eq_sq₀ dist_nonneg dist_nonneg, eq_comm]

theorem residual_le (h : HasResidual f) (x y : X) : residual f x y ≤ dist x y := by
  rw [← sq_le_sq₀ (residual_nonneg ..) dist_nonneg, h.residual_sq]
  exact sub_le_self _ (sq_nonneg _)

theorem lipschitz (h : HasResidual f) : LipschitzWith 1 f :=
  LipschitzWith.of_dist_le_mul (fun x y => by simpa using h.dist_le x y)

theorem continuous (h : HasResidual f) : Continuous f := h.lipschitz.continuous

theorem of_dist_eq (h : ∀ x y, dist (f x) (f y) = dist x y) : HasResidual f where
  dist_le x y := (h x y).le
  triangle x y z := by simp [residual, h]

theorem of_iso (h : Isometry f) : HasResidual f := of_dist_eq h.dist_eq

theorem residual_eq (h : HasResidual f) {x y : X} (hxy : residual f x y = 0) (z : X) :
    residual f x z = residual f y z := by
  apply le_antisymm
  · simpa only [hxy, zero_add] using h.triangle x y z
  · simpa only [(residual_comm f y x).trans hxy, zero_add] using h.triangle y x z

theorem residual_trans (h : HasResidual f) {x y z : X}
    (hxy : residual f x y = 0) (hyz : residual f y z = 0) : residual f x z = 0 :=
  (h.residual_eq hxy z).trans hyz

theorem pairing_of_zero [Zero X] [Zero Y] (h : HasResidual f) (hz : f 0 = 0)
    {x : X} (hx : residual f x 0 = 0) (y : X) :
    pairing (f x) (f y) = pairing x y := by
  rw [pairing, pairing, h.dist_sq x 0, h.dist_sq y 0, h.dist_sq x y, hz,
    h.residual_eq hx y, residual_comm f 0 y, hx]
  ring

/-- Minkowski for pairs of nonnegative reals. -/
private theorem minkowski {a b c p q r s t u : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (ea : a ^ 2 = p ^ 2 + s ^ 2) (eb : b ^ 2 = q ^ 2 + t ^ 2)
    (ec : c ^ 2 = r ^ 2 + u ^ 2) (er : r ≤ p + q) (eu : u ≤ s + t) :
    c ≤ a + b := by
  have h : p * q + s * t ≤ a * b := by
    apply le_of_sq_le_sq _ (mul_nonneg ha hb)
    rw [mul_pow, ea, eb]
    linear_combination sq_nonneg (p * t - q * s)
  apply le_of_sq_le_sq _ (add_nonneg ha hb)
  rw [ec, add_sq, ea, eb]
  linear_combination 2 * h + pow_le_pow_left₀ hr er 2 + pow_le_pow_left₀ hu eu 2

theorem residual_comp_sq {g : Y → Z} (hg : HasResidual g) (hf : HasResidual f)
    (x y : X) :
    residual (g ∘ f) x y ^ 2 = residual f x y ^ 2 + residual g (f x) (f y) ^ 2 := by
  have h : dist ((g ∘ f) x) ((g ∘ f) y) ≤ dist x y :=
    (hg.dist_le (f x) (f y)).trans (hf.dist_le ..)
  rw [residual_sq_of_le h, hf.residual_sq, hg.residual_sq]
  simp only [Function.comp_apply]
  ring

theorem comp {g : Y → Z} (hg : HasResidual g) (hf : HasResidual f) :
    HasResidual (g ∘ f) where
  dist_le x y := (hg.dist_le (f x) (f y)).trans (hf.dist_le ..)
  triangle x y z :=
    minkowski (residual_nonneg ..) (residual_nonneg ..)
      (residual_nonneg ..) (residual_nonneg ..)
      (hg.residual_comp_sq hf ..) (hg.residual_comp_sq hf ..) (hg.residual_comp_sq hf ..)
      (hf.triangle x y z) (hg.triangle ..)

end HasResidual

theorem HasResidual.map_interp
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CAT0 X] [CAT0 Y]
    {f : X → Y} (h : HasResidual f) (x y : X) (t : ℝ) :
    f (interp x y t) = interp (f x) (f y) t := by
  rw [← interp_clamp, ← interp_clamp (f x)]
  generalize he : max 0 (min t 1) = s
  have hs : 0 ≤ s := he ▸ le_max_left ..
  have hs' : s ≤ 1 := he ▸ max_le zero_le_one (min_le_right ..)
  let z := interp x y s
  have hzx : dist (f x) (f z) ^ 2 + residual f x z ^ 2 =
      (s * dist x y) ^ 2 := by
    rw [← h.dist_sq, dist_comm, dist_interp_left x y hs hs']
  have hzy : dist (f y) (f z) ^ 2 + residual f y z ^ 2 =
      ((1 - s) * dist x y) ^ 2 := by
    rw [← h.dist_sq, dist_comm, dist_interp_right x y hs hs']
  have htri := h.triangle x z y
  rw [residual_comm f z y] at htri
  change f z = _
  symm
  rw [← dist_le_zero, ← sq_le_sq₀ dist_nonneg le_rfl]
  linear_combination
    dist_interp_sq_le (f x) (f y) (f z) hs hs' +
    (1 - s) * hzx + s * hzy + s * (1 - s) * h.dist_sq x y +
    s * (1 - s) * pow_le_pow_left₀ (residual_nonneg ..) htri 2 +
    sq_nonneg ((1 - s) * residual f x z - s * residual f y z)

end OAI.NumberTheory.Langlands
