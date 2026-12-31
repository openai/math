module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Course
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Scale
import Mathlib.Tactic.Ring

/-!
# Exchange residual

Reaching high widths incurs two costs: gate (the fixed-width term)
and high comparison (all other Koszul terms). The kernel error on
the gate is billed separately. This file computes the scaling limit
of the rest (per unit offset area).
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Course

open Filter Topology

variable {W J : Type*} [AddCommGroup W] [Module ℝ W]
  (D : Course W J) (c : Collar W) {m : ℕ}

def base (n : ℝ) : ℝ :=
  (D.ordinary n D.x0 - D.κ * D.whole n) +
  (D.band c n D.x0 - D.κ * D.core n)

def increment (n : ℝ) (k : ℕ) : ℝ :=
  D.band c n (D.high n k) - D.paid n (D.high n k) (n + c.shift)

def residual (n : ℝ) : ℝ :=
  D.base c n + ∑ k ∈ Finset.range D.last, D.q k * D.increment c n k

private theorem block_growth {d : ℕ} {f : ℝ → W → ℝ} {g : W → ℝ}
    (h : ∀ v : W, Grows d (fun n => f n (n • v)) (g v)) :
    Grows d (fun n => D.block n (f n)) (D.block 1 g) := by
  unfold block
  apply Grows.sum
  intro j _
  rw [one_smul]
  exact (h _).const_mul _

variable [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul ℝ W]

private theorem base_growth
    (h : D.Valid m) (hc : ExcLead (m + m) m D.κ c.R c.G) :
    Grows (m + m) (D.base c) (D.κ * D.block 1 (fun v => D.R v 1 - c.R v 1)) := by
  let f (n : ℝ) (v : W) : ℝ :=
    (D.B (D.x0 + v) - D.κ * D.P v) +
    ((D.B (D.x0 + v) - c.G (D.x0 + v) n) - (D.κ * D.P v - D.κ * D.R v n))
  have hf (v : W) : Grows (m + m) (fun n => f n (n • v))
      (D.κ * (D.R v 1 - c.R v 1)) := by
    have u := h.total.ray D.x0 v
    have up := h.total.unary v
    have a := hc.ray D.x0 v 0
    simp only [add_zero] at a
    convert (u.sub up).add ((u.sub a).sub (up.sub (h.exc.unary v))) using 1
    ring
  convert D.block_growth hf using 1
  · ext n
    simp only [base, ordinary, whole, band, core, block, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    unfold f
    ring
  · simp only [block, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring

private theorem increment_growth
    (h : D.Valid m) (hc : ExcLead (m + m) m D.κ c.R c.G) (k : ℕ) :
    Grows (m + m) (fun n => D.increment c n k)
      (D.κ * D.block 1 (fun v => D.R (D.u k + v) 1 - c.R (D.u k + v) 1)) := by
  let f (n : ℝ) (v : W) : ℝ :=
    D.G (D.high n k + v) (n + c.shift) - c.G (D.high n k + v) n
  have hf (v : W) : Grows (m + m) (fun n => f n (n • v))
      (D.κ * (D.R (D.u k + v) 1 - c.R (D.u k + v) 1)) := by
    rw [mul_sub]
    simpa only [f, high, smul_add, ← add_assoc, add_zero] using
      (h.exc.ray D.x0 (D.u k + v) c.shift).sub (hc.ray D.x0 (D.u k + v) 0)
  convert D.block_growth hf using 1
  · ext n
    simp only [increment, band, paid, block, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    unfold f
    ring
  · simp only [block, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring

theorem residual_growth
    (h : D.Valid m) (hc : ExcLead (m + m) m D.κ c.R c.G) :
    Grows (m + m) (D.residual c) (D.κ * D.error c) := by
  unfold error test residual
  rw [mul_add, Finset.mul_sum]
  apply (D.base_growth c h hc).add
  refine Grows.sum fun k _ => ?_
  rw [mul_left_comm D.κ]
  exact (D.increment_growth c h hc k).const_mul _

/-- The scaled whole-box cost of a fixed order has a limit
proportional to its m-th power, independent of X width. -/
theorem paid_growth (h : D.Valid m) :
    ∃ C : ℝ, ∀ (x : W) (z : ℝ),
      Grows m (fun n => D.ordinary n x - D.paid n x z) (z ^ m * C) := by
  obtain ⟨f,hf⟩ := h.exc.fixed
  refine ⟨D.block 1 f, fun x z => ?_⟩
  convert D.block_growth (f := fun _ y => D.G (x + y) z)
    (g := fun v => z ^ m * f v) (fun v => hf x v z) using 1
  · ext n
    simp only [ordinary, paid, block, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simp only [block, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring

theorem eventually_paid (h : D.Valid m) (a : ℝ) :
    ∃ C : ℝ, ∀ (x : W) (z : ℝ), 0 < z → ∀ᶠ n in atTop,
      (D.T / n ^ m) * (a * D.ordinary n x - a * D.paid n x z) ≤ C * z ^ m := by
  obtain ⟨c,hc⟩ := D.paid_growth h
  refine ⟨D.T * (a * c) + 1, fun x z hz => ?_⟩
  have g := (Tendsto.const_mul a (hc x z)).const_mul D.T
  have l : D.T * (a * (z ^ m * c)) < (D.T * (a * c) + 1) * z ^ m := by
    rw [add_mul]
    convert lt_add_of_pos_right _ (show 0 < 1 * z ^ m by exact mul_pos one_pos (pow_pos hz _)) using 1
    ring
  filter_upwards [g.eventually (gt_mem_nhds l)] with n hn
  refine le_of_eq_of_le ?_ hn.le
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Course
