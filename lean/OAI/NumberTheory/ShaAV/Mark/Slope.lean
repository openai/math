module

public import OAI.NumberTheory.ShaAV.Analytic.Tail

/-!
# First jets and isolated transverse zeros

A quantitative first-jet condition at a point. It's stable under small
perturbations; if the tuple actually vanishes there, it has injective
linearization and (for integral series) no other zero in the residue disk.
-/

@[expose] public section
noncomputable section

namespace SAV.Mark

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC MvPowerSeries

variable {ι κ : Type*} [Fintype ι]

def slope (h : ι → ℂ) : MvPowerSeries ι ℂ →ₗ[ℂ] ℂ :=
  ∑ i, h i • coeff (Finsupp.single i 1)

lemma slope_apply (h : ι → ℂ) (F) :
    slope h F = ∑ i, h i * coeff (Finsupp.single i 1) F := by
  simp [slope]

lemma slope_smul (c : ℂ) (h : ι → ℂ) (F) :
    slope (c • h) F = c * slope h F := by
  simp [slope_apply, Finset.mul_sum, mul_assoc]

lemma sums_slope {w : World} [Mist.Ultra w.v] {F : MvPowerSeries ι ℂ}
    {x : ι → ℂ} {y : ℂ} (hs : w.Sums F x y)
    (hb : ∀ d, w.v (coeff d F) ≤ 1) (hx : w.sup x ≤ 1) :
    w.v (y - (constantCoeff F + slope x F)) ≤ w.sup x ^ 2 := by
  simpa only [slope_apply, mul_comm] using hs.ultra_linear hb hx

lemma slope_realize (w : World) [Mist.Ultra w.v] {h : ι → ℂ} (hh : w.sup h = 1)
    {a b : ℂ} (ha : w.v a ≤ 1) (hb : w.v b ≤ 1) :
    ∃ A : MvPowerSeries ι ℂ, (∀ d, w.v (coeff d A) ≤ 1) ∧
      constantCoeff A = a ∧ slope h A = b := by
  classical
  have : Nonempty ι := by
    by_contra! he
    rw [w.sup_of_isEmpty] at hh
    exact zero_ne_one hh
  obtain ⟨i,hi⟩ := w.exists_eq_sup h
  rw [hh] at hi
  have hn : h i ≠ 0 := by simpa [w.v.eq_zero] using (ne_of_eq_of_ne hi one_ne_zero)
  refine ⟨C a + (b / h i) • X i, ?_, by simp, ?_⟩
  · intro d
    rw [map_add, map_smul, coeff_C, coeff_X]
    split <;> split <;> simp <;> mist only [ha,hb,hi]
  · have e j : Finsupp.single j (1 : ℕ) = Finsupp.single i 1 ↔ j = i :=
      (Finsupp.single_left_injective one_ne_zero).eq_iff
    simp [slope_apply, coeff_C, coeff_X, e]
    rw [mul_comm, div_mul_cancel₀ _ hn]

/-- Quantitative regularity: in every unit direction, some value
or directional derivative has size at least one. -/
def Sharp (w : World) (F : κ → MvPowerSeries ι ℂ) : Prop :=
  ∀ h, w.sup h = 1 →
    ¬ (∀ i, w.v (constantCoeff (F i)) < 1 ∧ w.v (slope h (F i)) < 1)

variable {w : World}

lemma first_le [Mist.Ultra w.v] {h : ι → ℂ} (hh : w.sup h = 1) {B : ℝ}
    {A : MvPowerSeries ι ℂ} (hb : ∀ d, w.v (coeff d A) ≤ B) :
    w.v (constantCoeff A) ≤ B ∧ w.v (slope h A) ≤ B := by
  refine ⟨by simpa using hb 0, ?_⟩
  rw [slope_apply]
  simpa only [w.loss_ultra, one_mul] using
    w.v_sum Finset.univ (fun i => h i * coeff (Finsupp.single i 1) A)
      ((w.v.nonneg _).trans (hb 0)) (by
        intro i _
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.v.nonneg _) ((w.le_sup h i).trans hh.le)).trans (hb _))

namespace Sharp

variable {F : κ → MvPowerSeries ι ℂ}

lemma perturb [Mist.Ultra w.v] (h : Sharp w F) {G : κ → MvPowerSeries ι ℂ} {B : ℝ} (hB : B < 1)
    (hb : ∀ i d, w.v (coeff d (G i - F i)) ≤ B) :
    Sharp w G := by
  intro t ht hg
  apply h t ht
  intro i
  obtain ⟨h₀,h₁⟩ := first_le ht (hb i)
  rw [map_sub] at h₀ h₁
  mist only [h₀,h₁,hB,hg i]

lemma detects (h : Sharp w F) (hz : ∀ i, constantCoeff (F i) = 0)
    {t : ι → ℂ} (ht : t ≠ 0) :
    ∃ i, w.sup t ≤ w.v (slope t (F i)) := by
  have : Nonempty ι := (Function.ne_iff.mp ht).nonempty
  obtain ⟨j,hj⟩ := w.exists_eq_sup t
  have hp := w.sup_pos.mpr ht
  by_contra! hall
  apply h ((t j)⁻¹ • t) (by rw [World.sup_smul, map_inv₀, hj, inv_mul_cancel₀ hp.ne'])
  intro i
  rw [hz, slope_smul, map_mul, map_inv₀, hj]
  exact ⟨by simp, (inv_mul_lt_one₀ hp).mpr (hall i)⟩

lemma injective (h : Sharp w F) (hz : ∀ i, constantCoeff (F i) = 0)
    (t : ι → ℂ) (hs : ∀ i, slope t (F i) = 0) :
    t = 0 := by
  by_contra ht
  obtain ⟨i,hi⟩ := h.detects hz ht
  rw [hs i, map_zero] at hi
  exact (w.sup_pos.mpr ht).not_ge hi

lemma isolated [Mist.Ultra w.v] (h : Sharp w F) (hz : ∀ i, constantCoeff (F i) = 0)
    (hb : ∀ i d, w.v (coeff d (F i)) ≤ 1)
    {t : ι → ℂ} (ht : w.sup t < 1) (hs : ∀ i, w.Sums (F i) t 0) :
    t = 0 := by
  by_contra hn
  obtain ⟨i,hi⟩ := h.detects hz hn
  have hq := sums_slope (hs i) (hb i) ht.le
  rw [hz, zero_add, zero_sub, w.v.map_neg] at hq
  rw [sq] at hq
  exact (mul_lt_of_lt_one_right (w.sup_pos.mpr hn) ht).not_ge (hi.trans hq)

end Sharp
end SAV.Mark
