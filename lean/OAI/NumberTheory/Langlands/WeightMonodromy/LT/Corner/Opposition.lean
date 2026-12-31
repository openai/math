module

public import OAI.NumberTheory.Langlands.CAT0Defs
public import Mathlib.Analysis.Real.Sqrt
import OAI.NumberTheory.Langlands.ConeSum
import OAI.NumberTheory.Langlands.CAT0ConeTranslation
import OAI.NumberTheory.Langlands.ConeContraction
import Mathlib.Tactic.LinearCombination

/-!
# Frames force an approximate opposite

A quantitative CAT(0) cone estimate used in the four-corner height comparison.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner

open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {X : Type*} [MetricSpace X] [Zero X]

@[expose] public section

/-- The two frames each balance the prefix point `ℓ` (nonpositive total pairing
with any point, up to a fee). The frames pair with each other at least
as well as `ℓ` pairs with itself; the two extra points also pair sufficiently
well with their respective opposite frames. These comparisons also have fees. -/
structure Faced (a : ι → X) (b : κ → X) (ℓ x y : X) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  left (z : X) : (∑ i, pairing (a i) z) + pairing ℓ z ≤ ε * dist z 0
  right (z : X) : (∑ j, pairing (b j) z) + pairing ℓ z ≤ ε * dist z 0
  cross : pairing ℓ ℓ ≤ (∑ i, ∑ j, pairing (a i) (b j)) + ε
  low : -pairing x ℓ ≤ (∑ j, pairing (b j) x) + ε
  high : -pairing y ℓ ≤ (∑ i, pairing (a i) y) + ε

def shortfall (A ε : ℝ) := 4*ε + 8*(ε*A + ε^2)

def undoFee (A ε : ℝ) := √(shortfall A ε + 2*A*√(shortfall A ε) + 2*ε)

def lossFee (A ε : ℝ) := 2*undoFee A ε + √(shortfall A ε)

end

variable {a : ι → X} {b : κ → X} {ℓ c d x y : X} {A ε : ℝ}
variable [CAT0Cone X]

private theorem residual (he : 0 ≤ ε) (hn : dist ℓ 0 ≤ A)
    (hc : pairing c c + pairing ℓ c ≤ ε * dist c 0) :
    dist (coneAdd c ℓ) 0 ^ 2 + 2*pairing c c ≤ 2*pairing ℓ ℓ + 4*(ε*A + ε^2) := by
  have g : dist c 0 ≤ A + dist (coneAdd c ℓ) 0 := by
    refine (dist_triangle ..).trans (add_le_add ?_ le_rfl)
    rwa [dist_comm, dist_coneAdd_left]
  have p := pairing_coneAdd_self c ℓ
  rw [pairing_self] at p
  rw [pairing_comm ℓ] at hc
  linear_combination 4*hc + 4*ε*g + 2*p + sq_nonneg (dist (coneAdd c ℓ) 0 - 2*ε)

private theorem cluster (he : 0 ≤ ε) (hn : dist ℓ 0 ≤ A)
    (hc : pairing c c + pairing ℓ c ≤ ε * dist c 0)
    (hd : pairing d d + pairing ℓ d ≤ ε * dist d 0)
    (h : pairing ℓ ℓ ≤ pairing c d + ε) :
    dist (coneAdd c ℓ) 0 ^ 2 + dist (coneAdd d ℓ) 0 ^ 2 + 2*dist c d ^ 2 ≤ shortfall A ε := by
  rw [dist_sq_eq c d, ← pairing_self c, ← pairing_self d, shortfall]
  linear_combination residual he hn hc + residual he hn hd + 4*h

private theorem undo_sq (c ℓ z : X) :
    dist (coneAdd (coneAdd z ℓ) c) z ^ 2 ≤
      dist (coneAdd c ℓ) 0 ^ 2 + 2 * dist z 0 * dist (coneAdd c ℓ) 0
        - 2 * (pairing z c + pairing z ℓ) := by
  have e := pairing_coneAdd_ge c ℓ (coneAdd z ℓ)
  rw [pairing_comm, pairing_comm ℓ, pairing_coneAdd_right, pairing_comm (coneAdd c ℓ)] at e
  have q := (abs_le.mp (abs_pairing_sub_le (coneAdd z ℓ) ℓ (coneAdd c ℓ))).2
  rw [dist_coneAdd_right, pairing_comm ℓ, pairing_coneAdd_right] at q
  have g := pairing_coneAdd_ge (coneAdd z ℓ) c z
  rw [pairing_coneAdd_left, pairing_comm c] at g
  rw [dist_sq_eq]
  simp only [← pairing_self, pairing_coneAdd_self]
  linear_combination 2*g + 2*e + 2*q


private theorem undo {z : X}
    (hz : dist z 0 ≤ A) (r : dist (coneAdd c ℓ) 0 ^ 2 ≤ shortfall A ε)
    (h : -pairing z ℓ ≤ pairing c z + ε) :
    dist (coneAdd (coneAdd z ℓ) c) z ≤ undoFee A ε := by
  apply Real.le_sqrt_of_sq_le
  rw [pairing_comm c] at h
  linear_combination undo_sq c ℓ z + r + 2*h + 2*dist z 0*Real.le_sqrt_of_sq_le r +
    2*√(shortfall A ε)*hz

variable [CompleteSpace X]

private theorem bary (a : ι → X) :
    ∃ c, (∑ i, pairing (a i) c) = pairing c c ∧
      ∀ z, (∑ i, pairing (a i) z) ≤ pairing c z := by
  have h := isConeWeightedSum_coneWeightedSum (s := Finset.univ) (w := fun _ => 1)
    (fun _ _ => zero_le_one) a
  exact ⟨_, by simpa only [one_mul] using h.eq, fun z => by simpa only [one_mul] using h.pairing_le z⟩

/-- Addition by the prefix is almost reversible on the two extra points,
using the nearly coincident frame sums. -/
public theorem Faced.loss (h : Faced a b ℓ x y ε)
    (hn : dist ℓ 0 ≤ A) (hx : dist x 0 ≤ A) (hy : dist y 0 ≤ A) :
    dist x y ≤ dist (coneAdd x ℓ) (coneAdd y ℓ) + lossFee A ε := by
  obtain ⟨c, ce, cs⟩ := bary a
  obtain ⟨d, de, ds⟩ := bary b
  have q : pairing ℓ ℓ ≤ pairing c d + ε := by
    apply h.cross.trans
    refine add_le_add (le_trans ?_ (cs d)) le_rfl
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [pairing_comm _ (a i)] using ds (a i)
  have near := cluster h.nonneg hn (ce ▸ h.left c) (de ▸ h.right d) q
  have x' := undo hx
    (by linear_combination (norm := (rw [← sub_nonneg]; ring_nf; positivity)) near)
     (h.low.trans (add_le_add (ds x) le_rfl))
  have y' := undo hy
    (by linear_combination (norm := (rw [← sub_nonneg]; ring_nf; positivity)) near)
     (h.high.trans (add_le_add (cs y) le_rfl))
  rw [dist_comm] at x'
  have dc : dist d c ≤ √(shortfall A ε) := by
    rw [dist_comm]
    exact Real.le_sqrt_of_sq_le
      (by linear_combination (norm := (rw [← sub_nonneg]; ring_nf; positivity)) near)
  refine (dist_triangle4 ..).trans ((add_le_add (add_le_add x'
    (dist_coneAdd_le (coneAdd x ℓ) d (coneAdd y ℓ) c)) y').trans ?_)
  unfold lossFee
  linear_combination dc

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner
