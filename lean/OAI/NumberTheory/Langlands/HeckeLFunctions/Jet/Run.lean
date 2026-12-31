module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Leaks.Leak
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.LinearCombination

/-!
# Paying for the mixed jump

For the analytic endgame we don't need limits of any lower-order
Euler coefficients. Only error bounds on the intersection comparison,
and a directed cost estimate on the *sum* of two differences on parallel
edges; this estimate along arbitrarily large scale parameters suffices.

Both families are amplified to generic rank exactly one before this step.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ED Filter Topology

/-- Jet length at scale n². Budget indexed by B. -/
def span (B : ℝ) (n : ℕ) : ℝ :=
  16 * B^2 * n^2

theorem span_pos {B : ℝ} {n : ℕ} (hB : 0 < B) (hn : 0 < n) : 0 < span B n := by
  unfold span
  positivity

variable {d : ℕ}

/-- Data at scale n²: intersection ranks `I` related to Euler values
`f`, with kernel error at the majorant bounded by `E`. -/
def Eddy (n : ℕ) (I f : Width (Spread d) → ℝ) (E : ℝ) : Prop :=
  ∃ k e, Leaks k e ∧ Leaks.test k n ≤ E ∧ ∀ W, W.Nonneg → f W = I W - e W + k W

/-- Comparison bound for two pairs of scaled widths,
via a lift of cost `c`. -/
def PaysAt (p : Dial) (B : ℝ) (I : ℕ → Width (Spread d) → ℝ) (c : ℝ) : Prop :=
  ∀ a, c < a → ∃ᶠ n in atTop,
    jump (fun s t => I n (scale n (sheet p d s t))) ≤ span B n * (n^2 * a)

def RunPays (B : ℝ) (I : ℕ → Width (Spread d) → ℝ) (c : ℝ) : Prop :=
  ∀ p, PaysAt p B I c

private theorem bound (p : Dial) (d : ℕ) :
    ∃ C : ℝ, ∀ n I f E (β : Dial → Bool → Fin d → ℝ), Crossings f β → Eddy n I f E →
      ∀ B a, jump (fun s t => I (scale n (sheet p d s t))) ≤ span B n * (n^2 * a) →
        0 < n → signed (β p) ≤ B^2 * a + C * (E / n^4) := by
  obtain ⟨C, hc, j⟩ := Leaks.bound_jump p d
  refine ⟨C/16, ?_⟩
  rintro n I f E β h ⟨k, e, hl, hk, he⟩ B a b hn
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 16 * n^4 by positivity)
  rw [← h.formula]
  refine (j k e hl n (fun s t => I (scale n (sheet p d s t))) _ (fun s t =>
    he _ (scale_nonneg _ (sheet_nonneg ..)))).trans ?_
  refine (add_le_add b (mul_le_mul_of_nonneg_left hk hc)).trans ?_
  unfold span
  apply le_of_eq
  field_simp

/-- For a sequence concentrating (error o(n⁴)) with probe
values converging to h, every late index successfully bounds h:
any runs, even chosen in response to a requested cost, suffice. -/
theorem eventually_pays_bound (p : Dial)
    (β : ℕ → Dial → Bool → Fin d → ℝ) (h B ε : ℝ) (he : 0 < ε)
    (bh : Tendsto (fun i => signed (β i p)) atTop (𝓝 h)) (E : ℕ → ℕ → ℝ)
    (err : Tendsto (fun p : ℕ × ℕ => E p.1 p.2 / p.2^4) (atTop.curry atTop) (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ f, Crossings f (β i) → ∀ I, (∀ n, 0 < n → Eddy n (I n) f (E i n)) →
      ∀ c, RunPays B I c → h ≤ B^2 * c + ε := by
  obtain ⟨C, j⟩ := bound p d
  have sm : ∀ᶠ p in atTop.curry atTop, C * (E p.1 p.2 / p.2^4) < ε/2 :=
    (err.const_mul C).eventually (gt_mem_nhds (by rw [mul_zero]; positivity))
  filter_upwards [bh.eventually (lt_mem_nhds (show h - ε/2 < h by linarith)),
    eventually_curry_iff.mp sm] with i hi ti f hf I hI c hc
  have lim : Tendsto (fun a => B^2 * a + ε) (𝓝[>] c) (𝓝 (B^2 * c + ε)) :=
    ((tendsto_id.const_mul _).add_const _).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with a ha
  obtain ⟨n, hn, ts, pos⟩ := ((hc p a ha).and_eventually (ti.and (eventually_gt_atTop 0))).exists
  linear_combination hi + ts + j n _ _ _ _ hf (hI n pos) B a hn pos

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
