module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.ExpectedBounds
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Optimizing expected upper bounds

Close the offered bounds under addition. To estimate a truncated
deviation, take the comparison radius to infinity while controlling the
large values by logarithmic integrability.

Adapts the truncation argument in the complex volume comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel Places Filter Topology

variable {Ω Z : Type*}

/-- Counterexample upper bounds consistent with the marginal expectation. -/
structure BoundOffers (p : ExpectationSpace Ω) (Z : Type*) where
  offers : (Ω → Z → ℝ) → ℝ → Prop
  add {f g c d} : offers f c → offers g d → offers (fun x z => f x z + g x z) (c+d)
  sound {f c} : offers f c → ∀ {l}, p.LogBounded l → (∀ x z, l x ≤ f x z) → p.mean l ≤ c

variable {p : ExpectationSpace Ω}

namespace BoundOffers

variable (q : BoundOffers p Z)

def OfferedOrZero (f : Ω → Z → ℝ) (c : ℝ) : Prop :=
  (f = (fun _ _ => 0) ∧ c = 0) ∨ q.offers f c

private lemma plus {f g c d} (hf : q.OfferedOrZero f c) (hg : q.OfferedOrZero g d) :
    q.OfferedOrZero (fun x z => f x z + g x z) (c+d) := by
  rcases hf with (⟨rfl, rfl⟩|hf)
  · simpa only [zero_add] using hg
  rcases hg with (⟨rfl, rfl⟩|hg)
  · exact .inr (by simpa only [add_zero] using hf)
  exact .inr (q.add hf hg)

variable [Nonempty Z]

def bounds : ExpectedBounds p Z where
  bound g d := ∃ f c, q.OfferedOrZero f c ∧
    ∃ l, p.LogBounded l ∧ (∀ x z, g x z ≤ f x z + l x) ∧ c + p.mean l ≤ d
  add ha hb := by
    obtain ⟨f, c, hf, l, hl, hle, h⟩ := ha
    obtain ⟨g, d, hg, k, hk, hle', h'⟩ := hb
    refine ⟨_, _, q.plus hf hg, _, hl.add hk, fun x z => ?_, ?_⟩
    · rw [add_add_add_comm (f x z)]
      exact add_le_add (hle x z) (hle' x z)
    rw [mean_add, add_add_add_comm]
    exact add_le_add h h'
  mono ha hg hd := by
    obtain ⟨f, c, hf, l, hl, hle, h⟩ := ha
    exact ⟨f, c, hf, l, hl, fun x z => (hg x z).trans (hle x z), h.trans hd⟩
  marginal hf :=
    ⟨_, _, .inl ⟨rfl, rfl⟩, _, hf, fun _ _ => (zero_add _).ge, (zero_add _).le⟩
  sound ha hn := by
    obtain ⟨f, c, hf, l, hl, hle, h⟩ := ha
    apply le_trans _ h
    rcases hf with (⟨rfl, rfl⟩|hf)
    · rw [zero_add]
      exact p.nonneg hl (fun x => ((hn x Classical.ofNonempty).trans (hle ..)).trans_eq
        (zero_add _))
    have := q.sound hf hl.neg fun x z => by
      linarith only [hle x z, hn x z]
    rw [mean_neg] at this
    linarith only [this]

lemma bound_of_offer {f c} (h : q.offers f c) : q.bounds.bound f c :=
  ⟨_, _, .inr h, _, .zero, fun _ _ => (add_zero _).ge, by rw [mean_zero, add_zero]⟩

end BoundOffers

namespace ExpectedBounds

variable (b : ℝ → ExpectedBounds p Z)

/--
Suppose we have cold benchmark C(h) above and tending to target z, and warm
value W (prelimit V(h)). If
* V(h) ≤ C(h) + A with A light and nonnegative,
* shortfall C(h) - V(h) costs at most D(h),
* W ≤ V(h), and, on light-tail cutoffs, V(h) ≤ W + e eventually
  where e ≥ 0,

then, for M ≥ 0, min M |W - z| costs at most lim D + 2 E A + e in the limiting bound system.

In particular we don't exchange limits and finitely additive means.
-/
lemma truncate
    (C : ℝ → ℝ) (z : ℝ) (hc : Tendsto C atTop (𝓝 z)) (hz : ∀ h, z ≤ C h)
    (V : ℝ → Ω → Z → ℝ) (W : Ω → Z → ℝ)
    (hw : ∀ h x y, W x y ≤ V h x y)
    (A B : Ω → ℝ)
    (ha : p.LogBounded A) (hb : p.LogBounded B)
    (ha0 : ∀ x, 0 ≤ A x) (hb0 : ∀ x, 0 ≤ B x)
    (hu : ∀ h x y, V h x y ≤ C h + A x)
    (D : ℝ → ℝ) (d : ℝ) (hd : Tendsto D atTop (𝓝 d))
    (hl : ∀ h, (b h).bound (fun x y => C h - V h x y) (D h))
    {e : ℝ} (herr : 0 ≤ e)
    (he : ∀ K, 0 < K → ∀ᶠ h in atTop, ∀ x y, B x ≤ K → V h x y ≤ W x y + e)
    {M : ℝ} (hm : 0 ≤ M) :
    (settle b).bound (fun x y => min M |W x y - z|) (d + 2 * p.mean A + e) := by
  have hz' (x y) : W x y ≤ z + A x :=
    ge_of_tendsto' (hc.add_const _) (fun h => (hw h x y).trans (hu h x y))
  intro δ hδ
  obtain ⟨K, hK⟩ := exists_gt (max 0 (M * p.mean B / (δ/2)))
  obtain ⟨kp, kt⟩ := max_lt_iff.mp hK
  rw [div_lt_iff₀' (half_pos hδ), ← div_lt_iff₀ kp] at kt
  filter_upwards [hd.eventually (ge_mem_nhds (lt_add_of_pos_right d (half_pos hδ))), he K kp]
    with h hD he'
  have hD : D h ≤ d + δ/2 := hD
  apply (b h).mono ((b h).add (hl h) ((b h).marginal
    (((ha.const_mul 2).add (p.logBounded_const e)).add ((hb.const_mul M).div_const K))))
  · intro x y
    rcases le_total (B x) K with hg|ht
    · have hw' : |W x y - z| ≤ z - W x y + 2 * A x := by
        rw [abs_le]
        constructor
        · linear_combination 2 * ha0 x
        · linear_combination 2 * hz' x y
      apply (min_le_right ..).trans
      have ht := div_nonneg (mul_nonneg hm (hb0 x)) kp.le
      linear_combination hw' + hz h + he' x y hg + ht
    · have hg := (le_div_iff₀ kp).mpr (mul_le_mul_of_nonneg_left ht hm)
      apply (min_le_left ..).trans
      linear_combination hu h x y + ha0 x + herr + hg
  rw [mean_add, mean_add, mean_const_mul, p.const_mean, mean_div_const, mean_const_mul]
  linarith only [hD, kt]

/-- A truncated absolute deviation bound controls the failure probability. -/
lemma hasFailureBound_abs_sub_le (b₀ : ExpectedBounds p Z) (F : Ω → Z → ℝ) {M d : ℝ} (hm : 0 < M)
    (h : b₀.bound (fun x y => min M |F x y|) d) :
    b₀.cone.HasFailureBound (fun x y => |F x y| ≤ M) (d/M) := by
  rw [div_eq_inv_mul]
  refine b₀.cone.mono (b₀.cone_scale h (fun _ _ => le_min hm.le (abs_nonneg _))
    (inv_pos.mpr hm).le) (fun x y => ?_) le_rfl
  rw [failureIndicator]
  split
  · exact mul_nonneg (inv_pos.mpr hm).le (le_min hm.le (abs_nonneg _))
  · rename_i hn
    rw [min_eq_left (le_of_not_ge hn), inv_mul_cancel₀ hm.ne']

end ExpectedBounds
end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling
