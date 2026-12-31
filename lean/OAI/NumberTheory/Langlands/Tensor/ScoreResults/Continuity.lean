module

public import OAI.NumberTheory.Langlands.Tensor.ScoreResults.SectorProof
import OAI.NumberTheory.Langlands.Tensor.Price.Compare
import OAI.NumberTheory.Langlands.Tensor.SoftContinuity
import OAI.NumberTheory.Langlands.Tensor.Format.Map

/-!
# Limits under change of scalars
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.ScoreResults

open Filter
open scoped Topology

variable {X K L R : Type} [Field K] [Field L] [CommSemiring R]
  {ι : Type*} {l : Filter ι}
  {p : ι → Price X K} {q : Price X L}
  {f : R →+* K} {g : R →+* L}

private lemma bound (r : Price X K) (τ : Tariff K) (hr : r.Law τ)
    {s : Finset X} (hs : s.Nonempty) (b : ℝ)
    (h : r.eval (.diag s hs) (fun _ : Bool => (1 : K)) < ↑b) :
    r.width τ s + (s.card + 1) * τ.side ≤ (s.card + 1) * (b / Real.log 2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b := r.width τ s + τ.side) ?_ (by positivity))
  · rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (hr.width_nonneg s) (by simp)) le_rfl
  have ne : r.eval (.diag s hs) (fun _ : Bool => (1 : K)) ≠ ⊥ := fun e =>
    one_ne_zero (congrFun (hr.bot_iff.mp e) false)
  rw [Price.width, dite_eq_left hs, sub_add_cancel]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  generalize r.eval (.diag s hs) (fun _ : Bool => 1) = a at *
  cases a with
  | bot => contradiction
  | coe => exact (WithBot.coe_lt_coe.mp h).le

variable
  (ht : ∀ {α} [Finite α] (A : Format X α) (t : α → R),
      Tendsto (fun i => (p i).eval A (f ∘ t)) l (𝓝 (q.eval A (g ∘ t))))
include ht

private lemma eventually_bound {s : Finset X} (hs : s.Nonempty) :
    ∃ D, ∀ᶠ i in l, ∀ τ, (p i).Law τ → (p i).width τ s + (s.card + 1) * τ.side ≤ D := by
  obtain ⟨b, hb⟩ := exists_gt (q.eval (.diag s hs) (fun _ : Bool => (1 : L)))
  cases b with
  | bot => exact (not_lt_bot hb).elim
  | coe b =>
    have h := ht (.diag s hs) (fun _ : Bool => 1)
    simp only [Function.comp_def, map_one] at h
    exact ⟨_, (h.eventually (gt_mem_nhds hb)).mono fun i hi τ hτ => bound _ τ hτ hs b hi⟩

variable {α : Type} [Finite α] {A : Format X α} {σ : α → ℝ}

private lemma tendsto_trial (c : Scheme A σ) (t : α → R) (n : ℕ) :
    Tendsto (fun i => c.trial (p i) (f ∘ t) n) l (𝓝 (c.trial q (g ∘ t) n)) := by
  unfold Scheme.trial
  apply (continuous_const_mul_price (by positivity)).tendsto _ |>.comp
  simp only [← soft_nonpos (le_refl (0 : ℝ))]
  refine tendsto_soft tendsto_const_nhds fun j => ?_
  simp only [Scheme.numerator, Price.ind_finprod_comp]
  exact (ht _ _).add_const _

theorem tendsto_score [Nonempty X] [ScoreAPI] (hp : ∀ᶠ i in l, ∃ τ, (p i).Law τ)
    {υ} (hq : q.Law υ) (hσ : A.LocalSum σ) (t : α → R) :
    Tendsto (fun i => (p i).score A (f ∘ t) σ) l (𝓝 (q.score A (g ∘ t) σ)) := by
  let c : Scheme A σ := Format.map_id A ▸ histogram A hσ id
  have h := c.tendsto_trial hq hσ (g ∘ t)
  have pos := eventually_gt_atTop (0 : ℕ)
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨n, hn, hn'⟩ := (pos.and (h.eventually (lt_mem_nhds hb))).exists
    filter_upwards [hp, (tendsto_trial ht c t n).eventually (lt_mem_nhds hn')] with i ⟨_, hi⟩ hi'
    exact hi'.trans_le (c.trial_le hi.score hσ _ hn)
  · intro b hb
    obtain ⟨s, hs, hA⟩ := Scheme.sites A
    obtain ⟨D, hD⟩ := eventually_bound ht hs
    have k := h.add ((WithBot.continuous_coe.tendsto _).comp (Scheme.tendsto_err (D * Nat.card α)))
    rw [WithBot.coe_zero, add_zero] at k
    obtain ⟨n, hn, hn'⟩ := (pos.and (k.eventually (gt_mem_nhds hb))).exists
    filter_upwards [hp, hD, ((tendsto_trial ht c t n).add_const _).eventually (gt_mem_nhds hn')]
      with i ⟨_, hi⟩ hD hi'
    exact (c.le_trial hi hσ _ hn hs hA (hD _ hi)).trans_lt hi'

end OAI.NumberTheory.Langlands.Tensor.ScoreResults
