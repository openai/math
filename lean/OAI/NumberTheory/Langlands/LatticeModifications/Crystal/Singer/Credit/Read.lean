module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Cells.Good
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Average

/-! Reading passes from a credit certificate. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Credit

open scoped Classical BigOperators

private lemma small {a b c η : ℝ} (hη : 0 ≤ η)
    (ha : a ≤ b + η) (hc : c ∈ Set.Icc 0 1) :
    a * c ≤ b * c + η := by
  apply (mul_le_mul_of_nonneg_right ha hc.1).trans
  rw [add_mul]
  gcongr
  exact mul_le_of_le_one_right hη hc.2

variable {n S α : Type} [Fintype n] [Fintype S] [Fintype α]
  {c : Cells S α} {d : ℕ} {G R : ℝ} {x y : n → ℝ} {z η m M : ℝ}
  (b : Credit c d G R x y z) (hc : c.Good d η m M)

include b hc

private lemma low (hm : 0 < m) (j) (hy : y j ≤ η * m) :
    b.X j - 3 * η ≤ ∑ a, b.J a := by
  have hl : m * ∑ a, (c.mass d a - b.Y j a) ≤
      ∑ a, c.w a * (c.mass d a - b.Y j a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
      (hc.lower a) (sub_nonneg.mpr (b.Ycap j a).2)
  rw [Finset.sum_sub_distrib, hc.total] at hl
  simp only [mul_sub, Finset.sum_sub_distrib] at hl
  have hy' : 1 - 3 * η ≤ ∑ a, b.Y j a := by
    apply (mul_le_mul_iff_right₀ hm).mp
    linarith [hc.mean, hc.paid (b.slow j) (fun a ↦ (b.Ycap j a).1)]
  rw [← b.total j]
  refine le_trans ?_ (Finset.sum_le_sum fun a _ ↦ b.spill j a)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hc.total]
  linarith

private lemma high (hm : 0 < m) (he : 0 < η) (j) :
    b.X j - y j - 2 * (η * m) ≤ ∑ a, c.w (a j) * b.J a := by
  apply le_trans _ (b.weighted j)
  refine le_trans ?_ (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
    (b.spill j a) (hm.le.trans (hc.lower a)))
  simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  have hx : 1 - b.X j ∈ Set.Icc 0 1 :=
    ⟨sub_nonneg.mpr (b.Xcap j).2, sub_le_self _ (b.Xcap j).1⟩
  linarith [small (mul_pos he hm).le hc.mean hx, hc.paid (b.slow j) (fun a ↦ (b.Ycap j a).1)]

private lemma total_bound : ∑ a, b.J a ∈ Set.Icc 0 1 := by
  constructor
  · exact Finset.sum_nonneg fun a _ ↦ (b.Jcap a).1
  · apply (Finset.sum_le_sum fun a _ ↦ (b.Jcap a).2).trans
    rw [← Fintype.prod_sum (fun _ ↦ c.mass d)]
    simp [hc.total]

public theorem pass [Nonempty n] {T : Tolerance} (he : 0 < η) (hm : m ∈ Set.Ioc (0:ℝ) 1)
    (ht : 7 * η ≤ T.ε) (hd : T.δ ≤ η * m) (hn : M ^ 2 ≤ T.N * η ^ 2)
    (hf : factor d (Fintype.card S) G ∈ Set.Icc (1 - η) (1 + η))
    (hr : R ≤ 1 + η) (hz : z ∈ Set.Icc 0 1) :
    Pass T x y z := by
  have hx (j) : 1 - x j - η ≤ b.X j := by
    simpa [sub_le_iff_le_add] using (b.fast j).trans (small he.le hf.2 (b.Xcap j))
  have hJ : ∑ a, b.J a ≤ 1 - z + 2 * η := by
    have hz' : 1 - z ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩
    have h := small he.le (sub_le_iff_le_add.mp hf.1) (b.total_bound hc)
    linarith only [h, b.whole, small he.le hr hz']
  constructor
  · intro j hy
    linarith only [b.low hc hm.1 j (hy.trans hd), hx j, hJ, ht, he]
  · intro hN
    have hm' := mul_le_of_le_one_right he.le hm.2
    have hu : 𝔼 j, (1 - 3 * η - (x j + y j)) ≤ 𝔼 j, ∑ a, c.w (a j) * b.J a := by
      refine Finset.expect_le_expect fun j _ ↦ le_trans ?_ (b.high hc hm.1 he j)
      linarith only [hx j, hm']
    rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty] at hu
    have hu' := hu.trans (average_tilt (fun a ↦ hm.1.le.trans (hc.lower a)) hc.upper
      (c.mass_nonneg d) hc.total (fun a ↦ (b.Jcap a).1) (fun a ↦ (b.Jcap a).2)
      he (hn.trans (by gcongr)))
    have hp := small (mul_pos he hm.1).le hc.mean (b.total_bound hc)
    linarith only [hu', hp, ht, hJ, hm']

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Credit
