module
public import OAI.NumberTheory.ShaAV.Metric.Forms
public import OAI.NumberTheory.ShaAV.Metric.Product
import OAI.NumberTheory.ShaAV.Metric.Poly

/-!
# Distortion for maps given by homogeneous coordinates

Suppose a map is given by a basepoint-free system. The factor of
distortion comparing naive metrics is bounded adelically and locally
constant in the nonarchimedean setting. Also the map on points is
Lipschitz for chordal distance.

The proof compares two points via aligned representatives and polynomial
estimates. The key input is the lower bound for the system.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace SAV

namespace PV

variable (X : PV)

lemma exists_unit_align (w : World) (x y : X) :
    ∃ a b : ℂ, w.sup (a • X.coord x) = 1 ∧ w.sup (b • X.coord y) ≤ 1 ∧
      w.sup (a • X.coord x - b • X.coord y) ≤ X.chord w x y := by
  obtain ⟨c, hc, he⟩ := X.exists_align w x y
  obtain ⟨i, hi⟩ := X.exists_peak w x
  let a := (X.coord x i)⁻¹
  have ha : w.v a * X.size w x = 1 := by unfold a; mist only [hi.eq]
  refine ⟨a, a*c, ?_, ?_, ?_⟩
  · mist only [ha]
  · mist only [ha, hc]
  · rw [mul_smul, ← smul_sub]
    mist only [ha, he]

end PV

lemma exists_coeff_slack {ι : Type*} (P : MvPolynomial ι ℂ)
    (ha : ∀ d, P.coeff d ∈ alg) :
    ∃ c : Slack, ∀ w d, w.v (P.coeff d) ≤ c w := by
  obtain ⟨c, hc⟩ := Slack.exists_majorant_v_finite
    (fun d : P.support => ha d)
  refine ⟨c, fun w d => ?_⟩
  rcases eq_or_ne (P.coeff d) 0 with he|he
  · rw [he, map_zero]; exact c.nonneg _
  · exact hc w ⟨d, MvPolynomial.mem_support_iff.mpr he⟩

lemma exists_polyLip {ι : Type*} [Finite ι] (P : MvPolynomial ι ℂ)
    (ha : ∀ d, P.coeff d ∈ alg) :
    ∃ c : Slack, ∀ w, ∀ x y, w.sup x ≤ 1 → w.sup y ≤ 1 →
      w.v (P.eval x - P.eval y) ≤ c w * w.sup (x-y) := by
  obtain ⟨c, hc⟩ := exists_coeff_slack P ha
  refine ⟨Slack.arch P.support.card * c * Slack.arch P.totalDegree,
    fun w x y hx hy => ?_⟩
  have h := w.v_eval_sub_le P le_rfl (w.sup_nonneg (x-y)) (hc w)
    (fun i => (w.le_sup x i).trans hx)
    (fun i => (w.le_sup y i).trans hy)
    (fun i => w.le_sup (x-y) i)
  rw [one_pow, mul_one] at h
  mist only [h]

namespace PV

variable (X Y : PV) (d : ℕ) (f : X → Y) (a : X → ℂ)
  (P : Y.ι → MvPolynomial X.ι ℂ)

/-- Metric distortion bounds. -/
structure Distortion (w : World) (C : ℝ) : Prop where
  upper (x : X) : w.v (a x) * Y.size w (f x) / X.size w x ^ d ≤ C
  lower (x : X) : C⁻¹ ≤ w.v (a x) * Y.size w (f x) / X.size w x ^ d
  chord (x y : X) : Y.chord w (f x) (f y) ≤ C * X.chord w x y
  const [Mist.Ultra w.v] (x y : X) : X.chord w x y < C⁻¹ →
    w.v (a x) * Y.size w (f x) / X.size w x ^ d =
      w.v (a y) * Y.size w (f y) / X.size w y ^ d

variable (hX : X.Defined alg)
  (ha : ∀ x, a x ≠ 0)
  (hom : ∀ i, (P i).IsHomogeneous d)
  (ev : ∀ x i, (P i).eval (X.coord x) = a x * Y.coord (f x) i)
  (halg : ∀ i m, (P i).coeff m ∈ alg)

include hX ha hom ev halg in
private lemma ratio_bounds :
    ∃ c : Slack, ∀ w x, w.v (a x) * Y.size w (f x) / X.size w x ^ d ∈
      Set.Icc (c w)⁻¹ (c w) := by
  let F i := X.ev (P i)
  have hF i : F i ∈ X.forms d := X.ev_mem (hom i)
  have hFa i g (hg : Fixes g alg) : X.gal g (F i) = F i := by
    have : (P i).map g.toRingHom = P i :=
      MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map ..).trans (hg _ (halg i m))
    unfold F
    rw [(hX hg).gal_ev, this]
  obtain ⟨c, hc⟩ := X.form_sup_upper hX F hF hFa
  obtain ⟨c', hc'⟩ := X.form_sup_lower hX F hF hFa fun x =>
    ⟨Y.lead (f x), by simpa [F, X.ev_apply, ev] using ha x⟩
  refine ⟨c ⊔ c', fun w x => ?_⟩
  specialize hc w x
  specialize hc' w x
  have he : (fun i => F i x) = a x • Y.coord (f x) :=
    funext fun i => (X.ev_apply _ _).trans (ev x i)
  rw [he] at hc hc'
  rw [Set.mem_Icc]
  mist only [hc, hc', pow_pos (X.size_pos w x) d]

include hom ev halg

private lemma after_align :
    ∃ c : Slack, ∀ w x y, ∃ r s : ℂ,
      w.sup (r • Y.coord (f x)) = w.v (a x) * Y.size w (f x) / X.size w x ^ d ∧
      w.sup (s • Y.coord (f y)) ≤ w.v (a y) * Y.size w (f y) / X.size w y ^ d ∧
      w.sup (r • Y.coord (f x) - s • Y.coord (f y)) ≤ c w * X.chord w x y := by
  choose c hc using fun i => exists_polyLip (P i) (halg i)
  obtain ⟨c', hc'⟩ := Slack.uniform c
  refine ⟨c', fun w x y => ?_⟩
  obtain ⟨r, s, hr, hs, he⟩ := X.exists_unit_align w x y
  refine ⟨r^d * a x, s^d * a y, ?_, ?_, ?_⟩
  · rw [w.sup_smul, map_mul, map_pow]
    have hr' : w.v r ^ d * X.size w x ^ d = 1 := by
      rw [← mul_pow, show w.v r * X.size w x = 1 by mist only [hr], one_pow]
    mist only [hr', pow_pos (X.size_pos w x) d]
  · rw [w.sup_smul, map_mul, map_pow]
    have hs' : w.v s ^ d * X.size w y ^ d ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by mist only) (by mist only [hs])
    mist only [hs', pow_pos (X.size_pos w y) d]
  · refine w.sup_le (by mist only) fun i => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← ev, ← ev, ← (hom i).eval_smul, ← (hom i).eval_smul]
    exact (hc i w _ _ hr.le hs).trans
      (mul_le_mul (hc' i w) he (w.sup_nonneg _) (c'.nonneg _))

include hX ha

lemma exists_distortion :
    ∃ c : Slack, ∀ w,
      X.Distortion Y d f a w (c w) ∧ ∀ i m, w.v ((P i).coeff m) ≤ c w := by
  obtain ⟨c, hc⟩ := X.ratio_bounds Y d f a P hX ha hom ev halg
  obtain ⟨b, hb⟩ := X.after_align Y d f a P hom ev halg
  choose e he using fun i => exists_coeff_slack (P i) (halg i)
  obtain ⟨k, hk⟩ := Slack.uniform e
  refine ⟨Slack.arch 2 * c * b * k, fun w => ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · intro x
    mist only [(hc w x).2]
  · intro x
    mist only [(hc w x).1]
  · intro x y
    obtain ⟨r, s, hr, -, h⟩ := hb w x y
    mist only [Y.chord_le_sub w (f x) (f y) r s, (hc w x).1, hr, h]
  · intro _ x y h
    have aux x y (h : X.chord w x y < (b w * c w)⁻¹) :
        w.v (a x) * Y.size w (f x) / X.size w x ^ d ≤
        w.v (a y) * Y.size w (f y) / X.size w y ^ d := by
      obtain ⟨r, s, hr, hs, he⟩ := hb w x y
      mist only [h, (hc w x).1, hr, hs, he]
    have h' : X.chord w x y < (b w * c w)⁻¹ := by mist only [h]
    exact le_antisymm (aux x y h') (aux y x (by rwa [X.chord_comm]))
  · intro i m
    mist only [he i w m, hk i w]

end PV
end SAV
