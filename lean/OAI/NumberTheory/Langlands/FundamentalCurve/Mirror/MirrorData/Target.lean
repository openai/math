module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Data
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Surface determinant bookkeeping

A `Twist` is merely three integer coefficients, representing a
symmetric matrix for twisting on the surface. One distinguished
twist is formed from an axial diagonal twist (`B`, `H`) and a
number of integral graph divisors of slopes `r`. For this we define a
`target` section rank to attain while imposing specified conditions on
the graphs. The crossing terms are half-weighted because of double counting.
When the conditions are vacuous the target is just a determinant.
We also compute how much it drops on imposing one more condition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open scoped NNReal
open Filter

variable {L V : Type} [CompleteLattice L] [Ranked L]


structure Twist where
  c : ℤ
  d : ℤ
  e : ℤ

def Twist.line (w : Twist) (r : ℤ) : ℤ :=
  w.c * r^2 + 2*w.d*r + w.e

def Twist.diag (B H : ℤ) : Twist := ⟨B, 0, H⟩

/-- Rank on a twisted surface. `Q` is a cross term; the hypothesis
`Polar` below says that it computes whole degrees along the probe pencil. -/
def det (M : MirrorData L V) (x y : V) (N Q : ℝ) (w : Twist) : ℝ :=
  ((w.c : ℝ)*w.e - (w.d : ℝ)^2)*rk (⊤ : L) +
    N * (w.c*M.val y ⊤ + w.e*M.val x ⊤ - 2*w.d*Q) +
    N^2 * M.e x y

variable {J : Type} [Fintype J]

def Twist.graphs (B H : ℤ) (r : J → ℤ) : Twist :=
  ⟨B + Fintype.card J, -(∑ j, r j), H + ∑ j, r j^2⟩

theorem Twist.graphs_line (B H : ℤ) (r : J → ℤ) (p : ℤ) :
    (graphs B H r).line p = B*p^2 + H + ∑ j, (p - r j)^2 := by
  simp only [line, graphs, sub_sq', Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

variable [AddCommGroup V] (M : MirrorData L V) (x y : V) (N : ℝ) (B H : ℤ)

def Polar (Q : ℝ) : Prop :=
  ∀ r : ℤ, M.val (y + r • x) ⊤ =
    M.val y ⊤ + 2*r*Q + (r : ℝ)^2*M.val x ⊤

def row (r : ℤ) (u : L) : ℝ :=
  N*M.val (y + r • x) u + (B*(r : ℝ)^2+H)*rk u

def target (r : J → ℤ) (F : J → L) : ℝ :=
  M.det x y N 0 (.diag B H) +
    ∑ j, M.row x y N B H (r j) (F j) +
    (∑ j, ∑ k, ((r j : ℝ) - r k)^2 * rk (F j ⊓ F k)) / 2

theorem double_sq (r : J → ℝ) :
    (∑ j, ∑ k, (r j - r k)^2) =
      2*(Fintype.card J * ∑ j, r j^2) - 2*(∑ j, r j)^2 := by
  simp only [sub_sq', Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem target_top (Q : ℝ) (hq : M.Polar x y Q) (r : J → ℤ) :
    M.target x y N B H r ⊤ = M.det x y N Q (.graphs B H r) := by
  unfold Polar at hq
  simp only [target, row, det, Twist.diag, Twist.graphs, Pi.top_apply, inf_top_eq, hq,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, double_sq (fun j => (r j : ℝ))]
  push_cast
  ring

theorem double_row (j : J) (f : J → J → ℝ) (symm : ∀ i k, f i k = f k i)
    (supp : ∀ i, i ≠ j → ∀ k, k ≠ j → f i k = 0) (diag : f j j = 0) :
    (∑ i, ∑ k, f i k) = 2*∑ k, f j k := by
  rw [two_mul, ← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · rw [diag, sub_zero]
  · intro i _ hi
    rw [Finset.sum_eq_single j, symm, sub_self]
    · exact fun k _ => supp i hi k
    · simp
  · simp

theorem target_drop (r : J → ℤ) {F F' : J → L} (j : J)
    (h : ∀ k, k ≠ j → F k = F' k) :
    M.target x y N B H r F - M.target x y N B H r F' =
      M.row x y N B H (r j) (F j) - M.row x y N B H (r j) (F' j) +
      ∑ k, ((r j : ℝ) - r k)^2 * (rk (F j ⊓ F k) - rk (F' j ⊓ F k)) := by
  rw [target, target, add_sub_add_comm, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_eq_single j (by intro k _ hk; rw [h k hk, sub_self]) (by simp)
  rw [← sub_div]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  rw [double_row j]

  · rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = j
    · simp [hk]
    · rw [h k hk]
  · intro i k
    rw [sub_sq_comm, inf_comm (F i), inf_comm (F' i)]
  · intro i hi k hk
    rw [h i hi, h k hk, sub_self, mul_zero]
  · simp

/-- With one new condition at graph `j`, express the drop in target as
a difference of widths for the current conditions and new condition. -/
theorem target_width (r : J → ℤ) {F F' : J → L} (j : J)
    (h : ∀ k, k ≠ j → F k = F' k) (hj : F j = ⊤) :
    M.target x y N B H r F - M.target x y N B H r F' =
      (M.row x y N B H (r j) ⊤ +
        ∑ k, ((r j : ℝ) - r k)^2 * rk (F' j ⊔ F k)) -
      (N*M.val (y + r j • x) (F' j) +
        (Twist.graphs B H r).line (r j) * rk (F' j)) := by
  have row' :
      (N*M.val (y + r j • x) (F' j) + (Twist.graphs B H r).line (r j) * rk (F' j)) =
        M.row x y N B H (r j) (F' j) + ∑ k, ((r j : ℝ) - r k)^2 * rk (F' j) := by
    rw [Twist.graphs_line, row, ← Finset.sum_mul]
    push_cast
    ring
  rw [target_drop _ _ _ _ _ _ _ j h, hj, row', add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [top_inf_eq, ← mul_sub]
  congr 1
  linarith only [rk_sup_add_rk_inf (F' j) (F k)]

variable [CutOK L]

/-- Normalized target area including graph conditions. -/
def area (b h : ℝ) (s : J → ℝ≥0) (r : J → ℤ) (F : J → L) : ℝ :=
  b * (M.tilted y (rear s r) F).total +
    h * (b*rk (⊤ : L) + (M.tilted x s F).total) +
    M.graphEuler x y s r F

theorem continuous_area (b h : ℝ) (r : J → ℤ) (F : J → L) :
    Continuous (fun s => M.area x y b h s r F) := by
  simp only [area, tilted, graphEuler, Degree.total_add, Degree.total_sum,
    Degree.total_smul, coe_rear]
  fun_prop

theorem target_scale {I : Type} [Fintype I] (b h : ℝ) (hB : (B : ℝ) = N * b)
    (hH : (H : ℝ) = N*h)
    (s : I → ℝ≥0) (r : I → ℤ) (F : I → L) (tag : J → I)
    (count : ∀ f : I → ℝ, (∑ j, f (tag j)) = ∑ i, N * s i * f i) :
    M.target x y N B H (r ∘ tag) (F ∘ tag) =
      N^2 * M.area x y b h s r F := by
  have rowSum :
      (∑ j, M.row x y N B H (r (tag j)) (F (tag j))) =
        N^2 * ((∑ i, s i * M.val (y + r i • x) (F i)) +
          b * ∑ i, rear s r i * rk (F i) +
          h * ∑ i, s i * rk (F i)) := by
    rw [count (fun i => M.row x y N B H (r i) (F i))]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [row, coe_rear, hB, hH]
    ring
  have pairSum :
      (∑ j, ∑ k, ((r (tag j) : ℝ) - r (tag k))^2 * rk (F (tag j) ⊓ F (tag k))) =
        N^2 * ∑ i, ∑ k, (s i : ℝ)*s k*((r i : ℝ)-r k)^2 * rk (F i ⊓ F k) := by
    rw [count (fun i => ∑ k, ((r i : ℝ) - r (tag k))^2 * rk (F i ⊓ F (tag k))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [count (fun k => ((r i : ℝ) - r k)^2 * rk (F i ⊓ F k)),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have total (z) : (M.d z).total = M.val z ⊤ := rfl
  simp only [target, Function.comp_apply, rowSum, pairSum, area, tilted, Degree.total_add,
    Degree.total_sum, Degree.total_smul, Degree.total_cut, det, Twist.diag,
    graphEuler, hB, hH, total, Int.cast_zero]
  ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData
