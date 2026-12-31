module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lower
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith

/-!
# Convexity of pressure

Paper 4, `force:clip`. Here pressures are lengths along scalar paths of offers. They are
increasing and convex; applied to negative parameters, the decrease as a function of
the lowering parameter (clip) is concave.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set

private lemma midpoint_max {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : BddAbove (f '' Icc a b))
    (mid : ∀ x y z, a ≤ x → x ≤ z → z ≤ b → y - x = z - y → f y - f x ≤ f z - f y)
    (ha : f a ≤ 0) (hb : f b ≤ 0) (t) (ht : t ∈ Icc a b) : f t ≤ 0 := by
  let m := sSup (f '' Icc a b)
  have fm (u : ℝ) (hu : u ∈ Icc a b) : f u ≤ m := le_csSup hf (mem_image_of_mem _ hu)
  have mm : m ≤ m / 2 := by
    apply csSup_le ((nonempty_Icc.mpr hab).image _)
    rintro _ ⟨y, ⟨hya, hyb⟩, rfl⟩
    rcases le_total (y - a) (b - y) with h | h
    · have hy : 2 * y - a ∈ Icc a b := ⟨by linarith, by linarith⟩
      linarith [fm _ hy, mid a y _ le_rfl hy.1 hy.2 (by ring)]
    · have hy : 2 * y - b ∈ Icc a b := ⟨by linarith, by linarith⟩
      linarith [fm _ hy, mid _ y b hy.1 hy.2 le_rfl (by ring)]
  linarith [fm _ ht]

lemma convexOn_of_monotone_midpoint {s : Set ℝ} {f : ℝ → ℝ}
    (hs : Convex ℝ s) (hf : MonotoneOn f s)
    (mid : ∀ x y z, x ∈ s → y ∈ s → z ∈ s → x ≤ z → y - x = z - y → f y - f x ≤ f z - f y) :
    ConvexOn ℝ s f := by
  rw [convexOn_iff_slope_mono_adjacent]
  refine ⟨hs, fun a t b ha hb hat htb ↦ ?_⟩
  rw [div_le_div_iff₀ (sub_pos.mpr hat) (sub_pos.mpr htb)]
  have hab := (hat.trans htb).le
  have hsub : Icc a b ⊆ s := hs.ordConnected.out ha hb
  let e x := (f x - f a) * (b - a) - (f b - f a) * (x - a)
  suffices h : e t ≤ 0 by unfold e at h; linarith
  apply midpoint_max hab e _ _ (by simp [e]) (by simp [e]) t ⟨hat.le, htb.le⟩
  · refine ⟨(f b - f a) * (b - a), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    apply (sub_le_self _ (mul_nonneg (sub_nonneg.mpr (hf ha hb hab)) (sub_nonneg.mpr hx.1))).trans
    exact mul_le_mul_of_nonneg_right (sub_le_sub (hf (hsub hx) hb hx.2) le_rfl) (sub_nonneg.mpr hab)

  · intro x y z hax hxz hzb e'
    have hm := mid x y z (hsub ⟨hax, hxz.trans hzb⟩)
      (hsub ⟨by linarith, by linarith⟩) (hsub ⟨hax.trans hxz, hzb⟩) hxz e'
    unfold e
    linarith only [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hab),
      congrArg ((f b - f a) * ·) e']

variable {α : Type*} [Lattice α] [Ranked α] [Lowers α]
variable {s : Set ℝ} {e : ℝ → α}

/-- Coherent scalar path on a lower set of heights. -/
structure IsOfferPath (e : ℝ → α) (s : Set ℝ := univ) : Prop where
  isLower : IsLowerSet s
  lower_eq (t : ℝ) (ht : t ∈ s) (a : ℝ) (ha : 0 ≤ a) :
    lower a (e t) = e (t - a)

lemma IsOfferPath.le (he : IsOfferPath e s) {t t' : ℝ} (ht' : t' ∈ s) (ht : t ≤ t') :
    e t ≤ e t' := by
  simpa only [he.lower_eq t' ht' _ (sub_nonneg.mpr ht), sub_sub_cancel]
    using lower_le (t' - t) (e t')


lemma IsOfferPath.gap_sub (he : IsOfferPath e s) (g : α) {t t' : ℝ}
    (ht' : t' ∈ s) (ht : t ≤ t') :
    gap (e t') g - gap (e t) g = clip (e t') g (t' - t) := by
  rw [clip, he.lower_eq t' ht' _ (sub_nonneg.mpr ht), sub_sub_cancel]

lemma IsOfferPath.monotoneOn_gap (he : IsOfferPath e s) (g : α) :
    MonotoneOn (fun t ↦ gap (e t) g) s :=
  fun _ _ _ hb hab ↦ gap_mono_left (he.le hb hab) _

lemma IsOfferPath.convexOn_gap (he : IsOfferPath e s) (g : α) :
    ConvexOn ℝ s (fun t ↦ gap (e t) g) := by
  apply convexOn_of_monotone_midpoint he.isLower.ordConnected.convex (he.monotoneOn_gap _)
  intro x y z hx hy hz hxz h
  rw [he.gap_sub _ hy (by linarith), he.gap_sub _ hz (by linarith), h]
  exact clip_mono_left (he.le hz (by linarith)) _ _


lemma isOfferPath_lower (x : α) : IsOfferPath (fun t ↦ lower (-t) x) (Iic 0) where
  isLower := isLowerSet_Iic _
  lower_eq t ht a ha := by rw [← lower_add ha (neg_nonneg.mpr ht), neg_sub, sub_eq_add_neg]

lemma convexOn_gap_lower (x y : α) :
    ConvexOn ℝ (Ici 0) (fun t ↦ gap (lower t x) y) := by
  refine ⟨convex_Ici _, ?_⟩
  intro a ha b hb r s hr hs e
  rw [mem_Ici] at ha hb
  simpa only [smul_eq_mul, mul_neg, ← neg_add, neg_neg] using ((isOfferPath_lower x).convexOn_gap y).2
    (show -a ∈ Iic 0 from neg_nonpos.mpr ha)
    (show -b ∈ Iic 0 from neg_nonpos.mpr hb) hr hs e

lemma concaveOn_clip (x y : α) : ConcaveOn ℝ (Ici 0) (clip x y) :=
  (concaveOn_const _ (convex_Ici _)).sub (convexOn_gap_lower x y)

end OAI.NumberTheory.Langlands.LatticeModifications
