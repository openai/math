module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Coordinates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Elementary arithmetic of scales

Cf. analogous subpower arithmetic in this project (e.g.
`OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale` for ultrafilters). Here using
plain sequences. Estimates are on absolute values.

This builds on the proof of the return bounds.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace Stage

open Filter

variable (s : Stage)

lemma one_lt (n : ℕ) : 1 < s.k n :=
  one_lt_two.trans_le (s.two n)

lemma pos (n : ℕ) : 0 < s.k n := zero_lt_one.trans (s.one_lt n)

lemma k_rpow {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => s.k n ^ t) atTop atTop :=
  (tendsto_rpow_atTop ht).comp s.grows

lemma mul_rpow {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ n in atTop, C * s.k n ^ a < s.k n ^ b := by
  filter_upwards [(s.k_rpow (sub_pos.mpr hab)).eventually (eventually_gt_atTop C)] with n hn
  rwa [Real.rpow_sub (s.pos n), lt_div_iff₀ (Real.rpow_pos_of_pos (s.pos n) _)] at hn

lemma exp_neg_at {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => Real.exp (-(s.k n ^ a))) atTop (nhds 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (s.k_rpow ha)

variable {V W : Type*}

lemma little_const [Norm V] (c : V) : s.Little (fun _ => c) := fun _ ht =>
  (s.k_rpow ht).eventually (eventually_ge_atTop _)

variable {s}

namespace Little
section
variable [Norm V] [Norm W] {f : ℕ → V}

lemma mono (hf : s.Little f) {g : ℕ → W}
    (h : ∀ᶠ n in atTop, ‖g n‖ ≤ ‖f n‖) : s.Little g :=
  fun _ ht => (h.and (hf _ ht)).mono fun _ ⟨h₁,h₂⟩ => h₁.trans h₂

lemma of_le {b : ℕ → ℝ} (hb : s.Little b)
    (h : ∀ᶠ n in atTop, ‖f n‖ ≤ b n) : s.Little f :=
  hb.mono (h.mono fun _ h' => h'.trans (le_abs_self _))

lemma max {a b : ℕ → ℝ} (ha : s.Little a) (hb : s.Little b) :
    s.Little (fun n => max (a n) (b n)) := by
  intro t ht
  filter_upwards [ha t ht, hb t ht] with n han hbn
  rcases le_total (a n) (b n) with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

lemma reindex (hf : s.Little f) {t} (ht : Tendsto t atTop atTop) :
    (s.reindex t ht).Little (fun n => f (t n)) :=
  fun _ h => ht.eventually (hf _ h)

end

lemma norm [NormedAddCommGroup W] {g : ℕ → W} (hg : s.Little g) :
    s.Little (fun n => ‖g n‖) := hg.mono (by simp)

end Little

namespace Faint
section
variable [Norm V] [Norm W] {f : ℕ → V}

lemma mono (hf : s.Faint f) {g : ℕ → W}
    (h : ∀ᶠ n in atTop, ‖g n‖ ≤ ‖f n‖) : s.Faint g :=
  fun _ ht => (h.and (hf _ ht)).mono fun _ ⟨h₁,h₂⟩ => h₁.trans h₂

lemma of_le {b : ℕ → ℝ} (hb : s.Faint b)
    (h : ∀ᶠ n in atTop, ‖f n‖ ≤ b n) : s.Faint f :=
  hb.mono (h.mono fun _ h' => h'.trans (le_abs_self _))

lemma max {a b : ℕ → ℝ} (ha : s.Faint a) (hb : s.Faint b) :
    s.Faint (fun n => max (a n) (b n)) := by
  intro t ht
  filter_upwards [ha t ht, hb t ht] with n han hbn
  rcases le_total (a n) (b n) with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

lemma reindex (hf : s.Faint f) {t} (ht : Tendsto t atTop atTop) :
    (s.reindex t ht).Faint (fun n => f (t n)) :=
  fun _ h => ht.eventually (hf _ h)

end

lemma norm [NormedAddCommGroup W] {g : ℕ → W} (hg : s.Faint g) :
    s.Faint (fun n => ‖g n‖) := hg.mono (by simp)

end Faint

lemma Little.lt [Norm V] {f : ℕ → V} (hf : s.Little f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖f n‖ < s.k n ^ ε := by
  obtain ⟨b,hb,hb'⟩ := exists_between hε
  filter_upwards [hf b hb] with n hn
  exact hn.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (s.one_lt n) hb')

lemma Little.mul [NonUnitalNormedRing V] {f g : ℕ → V}
    (hf : s.Little f) (hg : s.Little g) : s.Little (fun n => f n * g n) := by
  intro t ht
  filter_upwards [hf _ (half_pos ht), hg _ (half_pos ht)] with n hn hn'
  nth_rw 1 [← add_halves t]
  rw [Real.rpow_add (s.pos n)]
  exact (norm_mul_le ..).trans (mul_le_mul hn hn' (norm_nonneg _)
    (Real.rpow_pos_of_pos (s.pos n) _).le)

lemma Little.pow [NormedRing V] {f : ℕ → V}
    (hf : s.Little f) (d : ℕ) : s.Little (fun n => f n ^ d) := by
  induction d with
  | zero => simp only [pow_zero]; exact s.little_const _
  | succ d ih => simp only [pow_succ]; exact ih.mul hf

lemma Little.add [NormedAddCommGroup V] {f g : ℕ → V}
    (hf : s.Little f) (hg : s.Little g) : s.Little (fun n => f n + g n) := by
  refine ((s.little_const (2:ℝ)).mul (hf.norm.max hg.norm)).of_le
    (Eventually.of_forall fun n => ?_)
  rw [two_mul]
  exact (norm_add_le ..).trans (add_le_add (le_max_left ..) (le_max_right ..))

lemma Faint.tendsto [NormedAddCommGroup V] {f : ℕ → V}
    (hf : s.Faint f) : Tendsto f atTop (nhds 0) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (zero_lt_one' ℝ)
  exact squeeze_zero_norm' (hf a ⟨ha, ha'⟩) (s.exp_neg_at ha)

lemma Faint.lt [Norm V] {f : ℕ → V}
    (hf : s.Faint f) {a : ℝ} (ha : a < 1) :
    ∀ᶠ n in atTop, ‖f n‖ < Real.exp (-(s.k n ^ a)) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt zero_lt_one ha)
  rw [max_lt_iff] at hb
  filter_upwards [hf b ⟨hb.1,hb'⟩] with n hn
  exact hn.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg
    (Real.rpow_lt_rpow_of_exponent_lt (s.one_lt n) hb.2)))

lemma Faint.bloat {f : ℕ → ℝ} (hf : s.Faint f) {a : ℝ} (ha : a < 1) :
    s.Faint (fun n => Real.exp (s.k n ^ a) * f n) := by
  intro t ht
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ha ht.2)
  rw [max_lt_iff] at hb
  filter_upwards [hf.lt hb', s.mul_rpow hb.1 2, s.mul_rpow hb.2 2] with n hn h₁ h₂
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left hn.le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

lemma Little.faint_mul [NonUnitalNormedRing V] {f g : ℕ → V}
    (hf : s.Little f) (hg : s.Faint g) : s.Faint (fun n => f n * g n) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (zero_lt_one' ℝ)
  apply (hg.norm.bloat ha').of_le
  filter_upwards [hf a ha] with n hn
  apply (norm_mul_le ..).trans
  exact mul_le_mul_of_nonneg_right
    (hn.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
    (norm_nonneg _)

lemma Faint.add [NormedAddCommGroup V] {f g : ℕ → V}
    (hf : s.Faint f) (hg : s.Faint g) : s.Faint (fun n => f n + g n) := by
  refine ((s.little_const (2:ℝ)).faint_mul (hf.norm.max hg.norm)).of_le
    (Eventually.of_forall fun n => ?_)
  rw [two_mul]
  exact (norm_add_le ..).trans (add_le_add (le_max_left ..) (le_max_right ..))

end Stage

lemma Seed.reindex {ι σ F : Type} [Fintype ι] [Fintype σ] [NormedField F]
    {s : Stage} {x : ι → F} {κ : ℝ} {idx : σ → ι} {e : ℕ → Equations idx}
    (h : Seed s x κ e)
    {t : ℕ → ℕ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop) :
    Seed (s.reindex t ht) x κ (fun n => e (t n)) where
  inj := h.inj
  mem := h.mem
  sep n := h.sep (t n)
  fresh n := h.fresh (t n)
  close i := (h.close i).reindex ht
  size := by
    obtain ⟨q,hq,hq'⟩ := h.size
    exact ⟨_, hq.reindex ht, fun n => hq' (t n)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
