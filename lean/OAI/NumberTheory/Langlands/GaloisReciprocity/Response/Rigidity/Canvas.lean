module

public import OAI.Probability.Langlands.CovarianceOuterProducts
public import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Calibrated singleton tangents and cold auxiliary tangents
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

structure Canvas (ι : Type) [Fintype ι] (M Y : Type) where
  T : M → Vec ι → Y
  minus : Vec ι → Y

namespace Canvas

variable {ι : Type} [Fintype ι]
    {M : Type} [NormedAddCommGroup M]
    {Y : Type} [MetricSpace Y] [Zero Y] (D : Canvas ι M Y)

def shift (t : ℝ) (v : M) (x : Vec ι) (s : ℝ) (e : Vec ι) : Y :=
  coneAdd (dilate t (D.T v x)) (dilate s (D.minus e))

/-- Flat translation along auxiliary projectors. -/
structure Expands (S : Vec ι → Prop) : Prop where
  neg {e f} (he : S e) (hf : S f) :
    pairing (D.minus e) (D.minus f) = ‖⟪e, f⟫_ℂ‖ ^ 2
  mixed (v : M) {x} (hx : x ≠ 0) {f} (hf : S f) :
    pairing (D.T v x) (D.minus f) = -(‖⟪x, f⟫_ℂ‖ ^ 2 / (‖v‖ ^ 2 + ‖x‖ ^ 2))
  expand {t t' s s' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hs : 0 ≤ s) (hs' : 0 ≤ s')
    {v w : M} {x y} (hx : x ≠ 0) (hy : y ≠ 0) {e f} (he : S e) (hf : S f) :
    pairing (D.shift t v x s e) (D.shift t' w y s' f) =
      t * t' * pairing (D.T v x) (D.T w y) +
      t * s' * pairing (D.T v x) (D.minus f) +
      s * t' * pairing (D.T w y) (D.minus e) +
      s * s' * pairing (D.minus e) (D.minus f)

structure Regular : Prop where
  trans : D.Expands (‖·‖ = 1)
  gram (v : M) {x y : Vec ι} (hx : x ≠ 0) (hy : y ≠ 0)
    (d : ℝ) (hd : ⟪x, y⟫_ℂ = d) :
    pairing (D.T v x) (D.T v y) =
      (‖v‖ ^ 2 + d)^2 / ((‖v‖ ^ 2 + ‖x‖ ^ 2) * (‖v‖ ^ 2 + ‖y‖ ^ 2))

lemma Expands.restrict {D : Canvas ι M Y} (h : D.Expands (fun _ => True)) :
    D.Expands (‖·‖ = 1) where
  neg _ _ := h.neg trivial trivial
  mixed _ _ hx _ _ := h.mixed _ hx trivial
  expand ht ht' hs hs' _ _ _ _ hx hy _ _ _ _ := h.expand ht ht' hs hs' hx hy trivial trivial

lemma unit_ne {v : M} (hv : ‖v‖ = 1) : v ≠ 0 := by rintro rfl; simp at hv

lemma unit_scale_ne {e : Vec ι} {t : ℝ} (he : ‖e‖ = 1) (ht : 0 < t) : t • e ≠ 0 :=
  smul_ne_zero ht.ne' (unit_ne he)

lemma unit_scale_norm {e : Vec ι} {t : ℝ} (he : ‖e‖ = 1) (ht : 0 < t) : ‖t • e‖ = t := by
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht.le]

lemma inner_self (x : Vec ι) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

lemma inner_scale_left (t : ℝ) (x y : Vec ι) : ⟪t • x, y⟫_ℂ = t * ⟪x, y⟫_ℂ := by
  rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]

lemma inner_scale_right (t : ℝ) (x y : Vec ι) : ⟪x, t • y⟫_ℂ = t * ⟪x, y⟫_ℂ := by
  rw [← Complex.coe_smul, inner_smul_right]

lemma eq_of_gram {x y : Y} (h : pairing x x + pairing y y ≤ 2 * pairing x y) : x = y := by
  rw [pairing_self, pairing_self] at h
  apply dist_eq_zero.mp
  nlinarith [dist_sq_eq x y]

end Canvas
end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
