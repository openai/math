module

public import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.Linarith

/-!
# Smooth-row chords

On a tile of scaled span L, tangent scores have essentially Euclidean
mutual distances, say with absolute error h. Chord interpolation gives
a model with error of order √(Lh); here we include a radial normalization
so norms and hence Gaussian tails are preserved exactly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palette

open Set

variable {X : Type*} [PseudoMetricSpace X] [Zero X] [CAT0Cone X]

private theorem chord_aux (a b x : X) {L h t : ℝ} (hh : 0 ≤ h) (hhL : h ≤ L)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hab : L - h ≤ dist a b)
    (ha : dist a x ≤ t * L + h) (hb : dist b x ≤ (1 - t) * L + h) :
    dist (interp a b t) x ^ 2 ≤ 4 * h * L := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have ht2 := mul_nonneg ht ht'
  have hl := hh.trans hhL
  calc
    _ ≤ _ := dist_interp_sq_le a b x ht ht1
    _ ≤ (1 - t) * (t * L + h)^2 + t * ((1 - t) * L + h)^2 -
        t * (1 - t) * (L - h)^2 :=
      sub_le_sub (add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ha _) ht')
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hb _) ht))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hhL) hab _) ht2)
    _ = 6 * (t * (1 - t)) * (h * L) + (1 - t * (1 - t)) * h ^ 2 := by ring
    _ ≤ _ := by
      have hv : 6 * (t * (1 - t)) ≤ 3 := by linarith only [sq_nonneg (t - 1/2)]
      linarith only [mul_le_mul_of_nonneg_right hv (mul_nonneg hh hl),
        mul_nonneg ht2 (sq_nonneg h), mul_le_mul_of_nonneg_left hhL hh]

private theorem normalize (p x : X) {e : ℝ} (he : dist p x ≤ e) (hp : 2 * e < dist x 0) :
    ∃ c, 0 ≤ c ∧ dist (dilate c p) 0 = dist x 0 ∧ dist (dilate c p) x ≤ 2 * e ∧
      |c - 1| * dist x 0 ≤ 2 * e := by
  have hn := (dist_nonneg (x := p)).trans he
  have hx : |dist x 0 - dist p 0| ≤ e := by
    exact abs_le.mpr ⟨by linarith [dist_triangle p x 0],
      by linarith [dist_triangle x p 0, dist_comm x p]⟩
  have hpos : 0 < dist p 0 := by linarith [(abs_le.mp hx).2]
  let c := dist x 0 / dist p 0
  have hc : 0 ≤ c := div_nonneg dist_nonneg hpos.le
  have hmul : c * dist p 0 = dist x 0 := div_mul_cancel₀ _ hpos.ne'
  have hc' : |c - 1| * dist p 0 ≤ e := by
    rw [← abs_of_pos hpos, ← abs_mul, sub_mul, hmul, one_mul]
    exact hx
  refine ⟨c, hc, (dist_dilate_zero p hc).trans hmul, ?_, ?_⟩
  · exact (dist_triangle _ p x).trans (by rw [dist_dilate_self p hc]; linarith)
  · have : dist x 0 ≤ 2 * dist p 0 := by linarith [(abs_le.mp hx).2]
    exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans (by linarith)

theorem chord (a b x : X) {L z h e : ℝ}
    (hz : |z| ≤ L / 2) (hh : 0 ≤ h) (hhe : h ≤ e) (he : 4 * h * L ≤ e^2) (hL : 8 * e < L)
    (han : dist a 0 = dist x 0) (hbn : dist b 0 = dist x 0) (hab : |dist a b - L| ≤ h)
    (ha : dist a x ≤ L / 2 + z + h) (hb : dist b x ≤ L / 2 - z + h) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ c, 0 ≤ c ∧
      dist (dilate c (interp a b t)) 0 = dist x 0 ∧
      dist (dilate c (interp a b t)) x ≤ 2 * e ∧
      |c * (t - 1/2) * dist a b - z| ≤ 3 * e := by
  have hen := hh.trans hhe
  have hl : 0 < L := by linarith only [hen, hL]
  obtain ⟨hz₀, hz₁⟩ := abs_le.mp hz
  let t := (L / 2 + z) / L
  have ht : 0 ≤ t := div_nonneg (by linarith only [hz₀]) hl.le
  have ht' : t ≤ 1 := (div_le_iff₀ hl).mpr (by linarith only [hz₁])
  have hm : t * L = L / 2 + z := div_mul_cancel₀ _ hl.ne'
  have hd := (abs_le.mp hab).1
  have hex := (chord_aux a b x hh (by linarith only [hhe, hL, hen] : h ≤ L) ht ht' (by linarith only [hd])
    (hm.symm ▸ ha) (by linarith only [hm, hb])).trans he
  have hd' : dist a b ≤ 2 * dist x 0 := by
    linarith only [han, hbn, dist_triangle a 0 b, dist_comm b 0]
  obtain ⟨c, hc, hc₁, hc₂, hc₃⟩ :=
    normalize _ x ((sq_le_sq₀ dist_nonneg hen).mp hex) (by linarith only [hhe, hL, hen, hd, hd'])
  refine ⟨t, ⟨ht, ht'⟩, c, hc, hc₁, hc₂, ?_⟩
  have heq : c * (t - 1/2) * dist a b - z =
      (t - 1/2) * ((c - 1) * dist a b + (dist a b - L)) := by linarith only [hm]
  rw [heq, abs_mul]
  have hc' : |(c - 1) * dist a b| ≤ 4 * e := by
    rw [abs_mul, abs_of_nonneg dist_nonneg]
    exact (mul_le_mul_of_nonneg_left hd' (abs_nonneg (c - 1))).trans (by linarith only [hc₃])
  have : |t - 1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith only [ht], by linarith only [ht']⟩
  exact (mul_le_mul this ((abs_add_le _ _).trans (add_le_add hc' hab)) (abs_nonneg _)
    (by norm_num)).trans (by linarith only [hhe, hen])

end OAI.NumberTheory.Langlands.LatticeModifications.Palette
