module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Baseline.LocalAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Baseline.Sort

/-!
# Removing the baseline

Counteracting a baseline P in a long mesh by shifting the slot number; use sorting
to implement the shift. Cost is compared only after clipping to a width independent
of the length of the mesh.
-/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Baseline

def clip (l u x : ℝ) := max l (min u x)

lemma clip_abs (l u x y : ℝ) : |clip l u x - clip l u y| ≤ |x-y| := by
  have h (z : ℝ) : |z-z| ≤ |x-y| := by simp
  exact (abs_max_sub_max_le_max ..).trans
    (max_le (h l) ((abs_min_sub_min_le_max ..).trans (max_le (h u) le_rfl)))

lemma clip_clip {l u c : ℝ} (hl : 0 ≤ l) (hu : u ≤ c) (x : ℝ) :
    clip l u (clip 0 c x) = clip l u x := by
  unfold clip
  rw [min_max_distrib_left, ← max_assoc, max_eq_left ((min_le_right ..).trans hl),
      ← min_assoc, min_eq_left hu]

def offset (Q g x : ℝ) := ⌊(Q - clip (-Q) Q x) / g⌋₊

variable {Q g : ℝ}

lemma offset_meas (hg : 0 < g) : Measurable (offset Q g) := by
  apply Antitone.measurable
  intro x y hxy
  unfold offset clip
  gcongr

lemma offset_le (hg : 0 < g) (x : ℝ) : offset Q g x ≤ ⌊2*Q/g⌋₊ := by
  unfold offset clip
  gcongr
  linarith [le_max_left (-Q) (min Q x)]

lemma offset_error (hQ : 0 < Q) (hg : 0 < g) (x : ℝ) :
    |x - (Q - offset Q g x * g)| ≤ x^2 / Q + g := by
  let s := clip (-Q) Q x
  apply (abs_sub_le x s _).trans
  apply add_le_add
  · have hv : 0 ≤ x^2 / Q := by positivity
    have hu : x-Q ≤ x^2 / Q := (le_div_iff₀ hQ).mpr (by nlinarith [sq_nonneg (x-Q)])
    have hl : -Q-x ≤ x^2 / Q := (le_div_iff₀ hQ).mpr (by nlinarith [sq_nonneg (x+Q)])
    have hs : x - x^2 / Q ≤ s :=
      le_max_of_le_right (le_min (by linarith) (by linarith))
    have hs' : s ≤ x + x^2 / Q :=
      max_le (by linarith) (min_le_of_right_le (by linarith))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hs : s ≤ Q := max_le (by linarith) (min_le_left ..)
    have h1 : (offset Q g x : ℝ) * g ≤ Q - s :=
      (le_div_iff₀ hg).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hs) hg.le))
    have h2 : Q - s < ((offset Q g x : ℝ) + 1)*g :=
      (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {B : Type} {c : ℝ} {μ : B → Measure Scores} {χ : B → ℝ} {b : Width B → ℝ}

variable {R T t η M : ℝ} {f : ℝ → ℝ}

lemma slot_error (hQ : 0 < Q) (hg : 0 < g) (hgη : g ≤ η)
    (hf : ∀ x, |f x - clip (-R) R x| ≤ η)
    {k : ℕ} (ht : t = T + k*g)
    (htl : 0 ≤ t-R) (htu : t+R ≤ c) (i : B) (s : Scores) :
    |clip (t-R) (t+R) (slide c (T-Q) g (offset Q g) k i s) - target f t i s| ≤
      (s.1^2 / Q + |s.1 + s.2.1 - s.2.2|) + 2*η := by
  let z := T-Q + (k+(offset Q g s.1 : ℝ))*g + s.2.2
  change |clip _ _ (clip 0 c z) - (t + f s.2.1)| ≤ _
  rw [clip_clip htl htu]
  apply (abs_sub_le _ (clip (t-R) (t+R) (t+s.2.1)) _).trans
  have h1 : |clip (t-R) (t+R) (t+s.2.1) - (t + f s.2.1)| ≤ η := by
    have eq : clip (t-R) (t+R) (t+s.2.1) = t + clip (-R) R s.2.1 := by
      simp [clip, add_max, add_min, sub_eq_add_neg]
    rw [eq, add_sub_add_left_eq_sub, abs_sub_comm]
    exact hf _
  apply (add_le_add (clip_abs ..) h1).trans
  rw [show z - (t + s.2.1) =
    (s.1 - (Q - offset Q g s.1 * g)) - (s.1 + s.2.1 - s.2.2) by
      unfold z; rw [ht]; ring]
  apply (add_le_add_left (abs_sub _ _) _).trans
  linarith only [offset_error hQ hg s.1, hgη]

variable [Fintype B] {H : ℝ}

lemma slot_bound (h : Laws c μ χ b) (hR : 0 < R)
    (hH : ∑ i, χ i ≤ H) (hm : ∀ i, Close M η (μ i))
    (hQ : 0 < Q) (hQη : M/Q ≤ η) (hg : 0 < g) (hgη : g ≤ η)
    (mf : Measurable f) (bf : ∀ x, |f x| ≤ R) (hf : ∀ x, |f x - clip (-R) R x| ≤ η)
    {k : ℕ} (ht : t = T + k*g)
    (htl : 0 ≤ t-R) (htu : t+R ≤ c) :
    b (target f t) ≤ b (slide c (T-Q) g (offset Q g) k) + 32 * R * H * η := by
  have hη := hg.trans_le hgη
  have hxy : t-R ≤ t+R := by linarith
  have hx : t-R ∈ Set.Icc 0 c := ⟨htl, hxy.trans htu⟩
  have hy : t+R ∈ Set.Icc 0 c := ⟨htl.trans hxy, htu⟩
  let u := slide (B := B) c (T-Q) g (offset Q g) k
  let v := const (t-R) ⊔ (const (t+R) ⊓ u)
  let w := target (B := B) f t
  have hu : Admissible c u :=
    admissible_slide (htl.trans hx.2) (offset_meas hg) _ _ _
  have hv : Admissible c v :=
    (admissible_const hx).sup ((admissible_const hy).inf hu)
  have hv' (i : B) (s) : v i s ∈ Set.Icc (t-R) (t+R) :=
    ⟨le_max_left .., max_le hxy (min_le_left ..)⟩
  have hw' (i : B) (s) : w i s ∈ Set.Icc (t-R) (t+R) := by
    obtain ⟨h1,h2⟩ := abs_le.mp (bf s.2.1)
    unfold w target
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  have hw : Admissible c w :=
    ⟨fun _ ↦ measurable_const.add (mf.comp (measurable_fst.comp measurable_snd)),
     fun i s ↦ ⟨htl.trans (hw' i s).1, (hw' i s).2.trans htu⟩,
     fun _ _ _ _ _ _ ↦ le_rfl⟩
  have he (i : B) : ∫ s, |v i s - w i s| ∂(μ i) ≤ 4*η := by
    let := h.prob i
    have h1 := (hm i).moment_int.div_const Q
    have h2 := (hm i).error_int
    apply (integral_mono (hv.int_diff hw i (μ i))
      ((h1.add h2).add (integrable_const (2*η)))
      (fun s ↦ slot_error hQ hg hgη hf ht htl htu i s)).trans
    rw [integral_add' (h1.add h2) (integrable_const _), integral_add' h1 h2,
      integral_div, integral_const]
    simp only [probReal_univ, one_smul]
    linarith only [(div_le_div_of_nonneg_right (hm i).moment_le hQ.le).trans hQη,
      (hm i).error_le]
  have hc := h.change_le hv hw htl hxy htu hv' hw' he
  rw [show t+R - (t-R) = 2*R by ring] at hc
  change b w ≤ b u + _
  have hl : b v ≤ b u := h.clip_le hu hx hy
  have hH' : (∑ i, χ i) * (4 * (2*R) * (4*η)) ≤ H * (4 * (2*R) * (4*η)) := by gcongr
  linarith only [hl, hc, hH']

public theorem result : Claim := by
  intro R H D ε hR hH hD hε
  let η := ε / (1 + 32*R*H + D)
  have hden : 0 < 1 + 32*R*H + D := by positivity
  have hη : 0 < η := div_pos hε hden
  have hbudget : η*D + 32*R*H*η ≤ ε := by
    have : η * (1 + 32*R*H + D) = ε := div_mul_cancel₀ _ hden.ne'
    linarith only [this, hη]
  refine ⟨η, hη, ?_⟩
  intro M hM
  let Q := M/η + 1
  have hQ : 0 < Q := by unfold Q; positivity
  have hQη : M/Q ≤ η := by
    rw [div_le_iff₀ hQ, mul_comm, ← div_le_iff₀ hη]
    unfold Q
    linarith
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop (2*Q),
    eventually_ge_atTop (2*Q/η)] with T hRT hQT hQT'
  intro N hN hgη B _ μ χ b h hχ hm hseed f mf bf hf
  have hT := hR.trans_le hRT
  let g := T/N
  have hN' : 0 < (N : ℝ) := by positivity
  have hg : 0 < g := div_pos hT hN'
  have hNg : N*g = T := mul_div_cancel₀ _ hN'.ne'
  let n := ⌊2*Q/g⌋₊
  have hn : n*g ≤ 2*Q := (le_div_iff₀ hg).mp (Nat.floor_le (by positivity))
  have hn' : (n : ℝ) ≤ N*η := by
    apply le_of_mul_le_mul_right _ hg
    rw [mul_right_comm, hNg]
    exact hn.trans ((div_le_iff₀ hη).mp hQT')
  have slot (k : ℕ) (hk : k ∈ Finset.range N) :
      b (target f (shift T N k)) ≤
        b (slide (3*T) (T-Q) g (offset Q g) k) + 32 * R * H * η := by
    have hlo : 0 ≤ k*g := by positivity
    have hhi : k*g ≤ T := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.mem_range.mp hk).le) hg.le).trans hNg.le
    apply slot_bound h hR hχ hm hQ hQη hg hgη mf bf hf
      (show shift T N k = T + k*g from rfl)
    · change 0 ≤ T + k*g - R
      linarith only [hlo,hRT]
    · change T + k*g + R ≤ _
      linarith only [hhi,hRT]
  have hstart (i : ℕ) (hi : i ∈ Finset.range (N+n)) :
      b (seed (3*T) (T-Q+i*g)) ≤ D := by
    have hlo : 0 ≤ i*g := by positivity
    have hhi := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.mem_range.mp hi).le) hg.le
    rw [Nat.cast_add, add_mul, hNg] at hhi
    apply hseed
    exact ⟨by linarith only [hlo,hQT], by linarith only [hhi,hn,hQT]⟩
  apply (Finset.sum_le_sum slot).trans
  rw [Finset.sum_add_distrib]
  have hs := h.slide_le (by positivity) (offset_meas hg) n (offset_le hg) N (T-Q) hg.le
  apply (add_le_add_left (hs.trans (Finset.sum_le_sum hstart)) _).trans
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_right hn' hD, mul_le_mul_of_nonneg_left hbudget hN'.le]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Baseline
