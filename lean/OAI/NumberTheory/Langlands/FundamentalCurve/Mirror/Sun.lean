module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Gram

/-! Sunlit surface widths. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


open MirrorData

def glass (w : Twist) : Mat := !![w.c,w.d;w.d,w.e]

lemma glass_symm (w) : (glass w).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma glass_left (w) : deg (glass w) ![1,0] = w.c := by
  simp [deg, glass, dotProduct, Fin.sum_univ_two, mulVec]

lemma glass_line (w) (r) : deg (glass w) ![r,1] = w.line r := by
  simp [deg, glass, dotProduct, Fin.sum_univ_two, mulVec, Twist.line]
  ring

lemma glass_sunny {w : Twist} (hc : |w.d| < w.c) (he : |w.d| < w.e) :
    Badge.Sunny (glass w) := by
  have h := (abs_nonneg _).trans_lt hc
  exact ⟨glass_symm _, by
    simp [det_fin_two, glass]
    nlinarith only [mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hc.le he (abs_nonneg _) h,
      sq_abs (a:=w.d)], h⟩

variable {L : Type} [AddCommGroup L]

def duo (n : ℤ) (x y : L) : Axes L := ![n • x, n • y]

lemma duo_left (n) (x y : L) : run (duo n x y) ![1,0] = n • x := by
  simp [run, duo, Fin.sum_univ_two]

lemma duo_line (n) (x y : L) (r) : run (duo n x y) ![r,1] = n • (y + r • x) := by
  simp [run, duo, Fin.sum_univ_two, smul_comm r n, add_comm]


variable [Phases]

namespace Badge

variable (b : Badge L)

lemma glass_gram (w n x y) :
    glass w + b.gram (duo n x y) =
      glass ⟨w.c + n^2*b.q x, w.d + n^2*b.cross x y, w.e + n^2*b.q y⟩ := by
  have h : b.cross (n • x) (n • y) = n^2*b.cross x y := by
    rw [cross_smul, cross_symm, cross_smul, cross_symm]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [glass, gram_apply, duo, cross_self, q_smul, h, b.cross_symm (n • y) (n • x)]

lemma sunny_gram (x y) {K n : ℤ}
    (hx : |b.cross x y| - b.q x < K)
    (hy : |b.cross x y| - b.q y < K)
    (hn : 0 < n) (w : Twist)
    (hc : |w.d| + K*n^2 ≤ w.c)
    (he : |w.d| + K*n^2 ≤ w.e) :
    Sunny (glass w + b.gram (duo n x y)) := by
  rw [glass_gram]
  have h := abs_add_le w.d (n^2*b.cross x y)
  rw [abs_mul, abs_of_nonneg (sq_nonneg n)] at h
  refine glass_sunny ?_ ?_ <;> dsimp
  · linarith only [h, hc, mul_lt_mul_of_pos_right hx (pow_pos hn 2)]
  · linarith only [h, he, mul_lt_mul_of_pos_right hy (pow_pos hn 2)]

end Badge



namespace Mosaic

open Filter

variable {C : Ac.{0}} [Space C] [Abel C] [Measured C] [LengthComplete C] {X : C}
variable [Division] [TorsionData] [UnaryLaws] [PhaseLaws] [TorsionLaws] [Random.API]


variable [SurfaceLaws] (a : Mosaic L X)

lemma glass_mass (x y : L) :
    ∃ K : ℤ, ∀ᶠ n : ℕ in atTop, ∀ w : Twist,
      |w.d| + K * (n:ℤ)^2 ≤ w.c → |w.d| + K * (n:ℤ)^2 ≤ w.e →
      (a.surface (duo n x y) (glass w) 0).mass =
        a.data.det x y ((n:ℝ)^2) (a.off x y) w := by
  have : ∀ᶠ K in atTop, ∀ i, |a.cross i x y| - a.q i x < K ∧
      |a.cross i x y| - a.q i y < K :=
    eventually_all.mpr (fun _ => (eventually_gt_atTop _).and (eventually_gt_atTop _))
  obtain ⟨K,hK⟩ := this.exists
  use K
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro w hc he
  rw [surface_mass _ (fun i => (a.badge i).sunny_gram x y (hK i).1 (hK i).2
    (by omega) w hc he), MirrorData.det, a.val_top, a.val_top]
  simp only [Badge.glass_gram, det_fin_two, data, euler, off, total]
  simp [glass, a.len_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold q cross Tile.q badge
  ring

end Mosaic

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
