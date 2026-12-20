module

public import OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip

/-!
# Leakage estimates imply distance estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open MeasureTheory ProbabilityTheory OAI.NumberTheory.HeckeWeil.AR

variable {a b ε s : ℝ}

private lemma int_le {f : ℝ → ℝ} (hi : Integrable f) (hab : a ≤ b)
    (hl : ∀ t, t ≤ a → f t = 0) (hr : ∀ t, b < t → f t = 0)
    (h : ∀ t ∈ Set.Ioc a b, f t ≤ ε) :
    (∫ t, f t) ≤ (b-a) * ε := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc a b)]
  · simpa [Real.volume_real_Ioc,hab] using
      setIntegral_mono_on hi.integrableOn (integrableOn_const (by simp)) measurableSet_Ioc h
  · intro t ht
    rcases le_or_gt t a with hl'|hl'
    · exact hl t hl'
    · exact hr t (lt_of_not_ge (fun k => ht ⟨hl',k⟩))

universe u
variable {X : Type u} [Flags X] [FlagTheory.{u}] {x y : X}

lemma dist_of_cuts (hab : a ≤ b) (hx : InCap a b x) (hy : InCap a b y)
    (h : ∀ t ∈ Set.Ioc a b, dist (cut x t) (cut y t) ≤ ε) :
    dist x y ≤ √((b-a)*((b-a)*ε)) := by
  apply Real.le_sqrt_of_sq_le
  refine (dist_sq_cap hx hy).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hab))
  rw [← integral_dist_cut]
  refine int_le (integrable_dist_cut x y) hab ?_ ?_ h
  · intro t ht; rw [hx.cut_top ht, hy.cut_top ht, dist_self]
  · intro t ht; rw [hx.cut_bot ht, hy.cut_bot ht, dist_self]

lemma dist_sq_of_leakage (hab : a ≤ b) (hx : InCap a b x) (hy : InCap a b y)
    (he : len x = len y) (hs : 0 ≤ s)
    (h : ∀ t, gap (cut x t) (cut y (t-s)) ≤ ε) :
    dist x y ^ 2 ≤ (b-a)*(2*((b-a)*ε + rate X * s)) := by
  refine (dist_sq_cap hx hy).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hab))
  rw [d1_eq, show gap y x = gap x y by rw [← sub_eq_zero,gap_sub_rev,he,sub_self], ← two_mul]
  refine mul_le_mul_of_nonneg_left ((gap_triangle x (shift y s) y).trans ?_) zero_le_two
  rw [gap_of_ge (le_shift _ hs), len_shift, add_sub_cancel_left]
  suffices gap x (shift y s) ≤ (b-a)*ε by gcongr
  rw [← integral_gap_cut]
  refine int_le (integrable_gap_cut ..) hab (fun t ht => gap_of_le ?_)
    (fun t ht => gap_of_le ?_) (fun t _ => by rw [cut_shift]; exact h t)
  · rw [cut_shift, hy.cut_top ((sub_le_self t hs).trans ht)]
    exact le_top
  · rw [hx.cut_bot ht]; exact bot_le

lemma dist_of_leakage (hab : a ≤ b) (hx : InCap a b x) (hy : InCap a b y)
    (hr : rate X = 1) (he : len x = len y) (hs : 0 ≤ s)
    (h : ∀ t, gap (cut x t) (cut y (t-s)) ≤ ε) :
    dist x y ≤ √((b-a)*(2*((b-a)*ε+s))) := by
  apply Real.le_sqrt_of_sq_le
  simpa [hr] using dist_sq_of_leakage hab hx hy he hs h


lemma tail (ha : 0 < a) (hx : displ 0 x = gaussianReal 0 2) :
    dist x (clip x (-a) a) ≤ √(16000000/a^6) := by
  apply Real.le_sqrt_of_sq_le
  have h := gaussian_clip hx ha
  norm_num at h
  exact h

lemma dist_gaussian (ha : 0 < a) (hx : displ 0 x = gaussianReal 0 2)
    (hy : displ 0 y = gaussianReal 0 2) (h : ∀ t, gap (cut x t) (cut y t) ≤ ε) :
    dist x y ≤ √(16000000/a^6) + √((a - -a)*((a - -a)*(2*ε))) + √(16000000/a^6) := by
  have hl : -a ≤ a := by linarith
  refine (dist_triangle4 ..).trans (add_le_add (add_le_add (tail ha hx)
    (dist_of_cuts hl (inCap_clip x hl) (inCap_clip y hl) ?_)) ?_)
  · intro t ht
    simp only [cut_clip, ite_eq_right ht.1.not_ge, ite_eq_left ht.2, dist_eq_d1,d1_eq]
    have g := gap_sub_rev (cut x t) (cut y t)
    rw [← tail_displ, ← tail_displ, hx,hy] at g
    linarith only [g,h t]
  · rw [dist_comm]; exact tail ha hy

end OAI.NumberTheory.ShaFiniteness.Arch
