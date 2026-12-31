module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Reclip
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelCrop
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Weak tail bounds for scores
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open Real

/-- Fourth-moment strength tail in the form of clipping accuracy. -/
@[mk_iff] structure Tail {X : Rack} {A : Alphabet} (x : X.Flag A) (D : ℝ) : Prop where
  size : dist x 0 ≤ D
  tail (R : ℝ) (hR : 0 < R) : dist (x.clip (-R) R) x ≤ D^2/R

namespace Tail
variable {X : Rack} {A : Alphabet} {x : X.Flag A} {D : ℝ}

lemma nonneg (hx : Tail x D) : 0 ≤ D := dist_nonneg.trans hx.size

lemma mono (hx : Tail x D) {E} (h : D ≤ E) : Tail x E where
  size := hx.size.trans h
  tail R hR := by tropical [hx.tail R hR, hR, h, hx.nonneg]

lemma snap (y : X.Flag A) {R : ℝ} (hy : y.InRange (-R) R) :
    dist (x.clip (-R) R) x ≤ 2 * dist y x := by
  have e : y.clip (-R) R = y := Score2.toScore_injective hy.clip_eq
  apply (dist_triangle _ y _).trans
  rw [two_mul]
  exact add_le_add (by simpa [e, dist_comm x y] using x.dist_clip_clip_le y (-R) R) le_rfl

lemma add {y : X.Flag A} {E : ℝ} (hx : Tail x D) (hy : Tail y E) :
    Tail (x+y) (4 * (D+E)) where
  size := (size_add x y).trans (by tropical [hx.size, hy.size, hx.nonneg, hy.nonneg])
  tail R hR := by
    have h (z : X.Flag A) : (z.clip (-(R/2)) (R/2)).InRange (-(R/2)) (R/2) :=
      z.inRange_clip (by linarith)
    have hb := (h x).add (h y)
    rw [← neg_add, add_halves] at hb
    refine (snap (x.clip (-(R/2)) (R/2) + y.clip (-(R/2)) (R/2)) hb).trans ?_
    refine (mul_le_mul_of_nonneg_left (dist_sum_le ..) zero_le_two).trans ?_
    tropical [hx.tail (R/2) (by positivity), hy.tail (R/2) (by positivity),
      hx.nonneg, hy.nonneg, hR]

lemma run_iff {B} (p : Port A B) :
    Tail (X.run p x) D ↔ Tail x D := by
  rw [tail_iff, tail_iff, ← X.run_zero p]
  simp only [← run_clip, Rack.dist_run]

open _root_.MeasureTheory

lemma of_fourth (hs : dist x 0 ≤ D)
    (g : ℝ → ℝ) (hg : Integrable g x.law) (hm : ∀ᵐ t ∂x.law, t^4 ≤ g t)
    (hc : (∫ t, g t ∂x.law) ≤ D^4) : Tail x D where
  size := hs
  tail R hR := by
    rw [Score2.dist_eq, Score2.toScore_clip, Score.d2_clip_eq]
    apply (sqrt_le_iff ..).mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow, ← pow_mul]
    refine le_trans ?_ (div_le_div_of_nonneg_right hc (sq_nonneg R))
    rw [← integral_div]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (hg.div_const _) ?_
    filter_upwards [hm] with t ht
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ ht
    rw [show 4 = 2+2 from rfl, pow_add]
    rcases lt_or_ge t (-R) with h | h
    · rw [min_eq_left (by linarith), max_eq_right h.le]
      gcongr 1 <;> nlinarith
    rcases le_or_gt t R with h' | h'
    · rw [min_eq_left h', max_eq_left h, sub_self, sq, zero_mul, zero_mul]
      positivity
    rw [min_eq_right h'.le, max_eq_left (by linarith)]
    gcongr 1 <;> nlinarith

lemma of_range (h : x.InRange (-D) D) (hD : 0 ≤ D) : Tail x D := by
  have hm : ∀ᵐ t ∂x.law, t^2 ≤ D^2 := by
    filter_upwards [Score.ae_mem_iff.mpr h] with t ht
    exact sq_le_sq' ht.1 ht.2
  have hi (c : ℝ) (hc : 0 ≤ c) : (∫ _t, c ∂x.law) ≤ c := by
    rw [integral_const, Score.law_real_univ, Rack.rk_top, smul_eq_mul]
    exact mul_le_of_le_one_left hc X.rank_le_one
  refine of_fourth ?_ _ (integrable_const _) ?_ (hi _ (by positivity))
  · apply le_of_sq_le_sq _ hD
    rw [← pairing_self, Score2.pairing_eq, Score.pair_self_eq_integral]
    exact (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (integrable_const _) hm).trans
      (hi _ (sq_nonneg _))
  · filter_upwards [hm] with t ht
    rw [show 4 = 2+2 from rfl, pow_add, pow_add]
    exact mul_self_le_mul_self (sq_nonneg _) ht

lemma image (hx : Tail x D) {Y : Rack} {B : Alphabet}
    (f : X.Flag A → Y.Flag B) (h0 : f 0 = 0)
    (hclip : ∀ a b, f (x.clip a b) = (f x).clip a b)
    (hdist : ∀ y, dist (f y) (f x) ≤ dist y x) :
    Tail (f x) D where
  size := by
    rw [← h0, dist_comm]
    exact (hdist _).trans ((dist_comm ..).trans_le hx.size)
  tail R hR := by
    rw [← hclip]
    exact (hdist _).trans (hx.tail R hR)

lemma clip (hx : Tail x D) {R} (hR : 0 ≤ R) :
    Tail (x.clip (-R) R) D where
  size := (size_clip _ hR).trans hx.size
  tail r hr := by
    have e : (x.clip (-R) R).clip (-r) r = (x.clip (-r) r).clip (-R) R := by
      apply Score2.ext
      funext t
      simp only [Score2.toScore_clip, Score.ge_clip]
      split_ifs <;> first | rfl | linarith
    rw [e]
    exact (Score2.dist_clip_clip_le ..).trans (hx.tail r hr)

end Tail

variable {S : Static} {X Y : Screen S} {A : Alphabet} {D : ℝ}

lemma play_clip (X : Screen S) (x : S.Flag A) (a b : ℝ) :
    X.play (x.clip a b) = (X.play x).clip a b := by
  apply Score2.ext
  funext t
  simp only [Score2.toScore_clip, Score.ge_clip, Screen.ge_play]
  split_ifs <;> simp

lemma flag_clip (B : Beam X Y) (x : X.Flag A) (a b : ℝ) :
    B.flag (x.clip a b) = (B.flag x).clip a b := by
  apply Score2.ext
  funext t
  simp only [Score2.toScore_clip, Score.ge_clip, Beam.ge_flag]
  split_ifs <;> simp

lemma Tail.play (X : Screen S) {x : S.Flag A} (hx : Tail x D) : Tail (X.play x) D := by
  refine hx.image X.play (by simp) (play_clip X x) (fun y ↦ ?_)
  rw [Screen.dist_play]
  exact mul_le_of_le_one_left dist_nonneg X.rank_le_one

open Tiles

variable {K : Sky} {F : Surface K S} {z : Shape K}

lemma Tail.of_proj (h : F.SlotLaw) (p : Pixel z) (hD : 0 ≤ D)
    {x : (F.slot z).Flag A} (hx : ∀ i, Tail ((p.proj F i).flag x) D) :
    Tail x D where
  size := p.dist_le_of_proj h hD fun i _ ↦ by simpa using (hx i).size
  tail R hR := p.dist_le_of_proj h (by positivity) fun i _ ↦ by
    rw [flag_clip]
    exact (hx i).tail R hR

lemma Tail.paint (h : F.SlotLaw) {p : Pixel z}
    {x : p.pane → S.Flag A} (hx : ∀ i, Tail (x i) D) :
    Tail (p.paint F x) D := by
  refine Tail.of_proj h p (hx (Classical.ofNonempty)).nonneg (fun i ↦ ?_)
  rw [p.proj_paint h]
  exact (hx i).play _

lemma Tail.rotate (h : F.SlotLaw) (p : Pixel z) {x : (F.slot z).Flag A}
    (hx : Tail x D) (g : p.pane → Equiv.Perm A) :
    Tail (p.rotate g x) D := by
  refine hx.image _ ?_ (p.rotate_clip h g x) (by simp [p.dist_rotate h])
  exact p.flag_ext h fun i ↦ by simp [p.proj_rotate h, rename]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
