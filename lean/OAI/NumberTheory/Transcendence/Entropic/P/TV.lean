module

public import OAI.NumberTheory.Transcendence.Entropic.P.Defs

/-!
# Stability in variation distance

Finite-support `Law` as in `Defs`; `μ.TV ν` (in [0,1]). We work entirely on
simplexes here; no ambient measurable structures are needed. Main estimates:

* `pinsker`: TV squared is at most KL.
* `avg_TV_cond`: given Y, expected TV distance of X-law to unconditioned
  X-law is at most sqrt(MI).
* `abs_CE_sub`: stability of conditional entropy under TV-small
  perturbations of the joint law, needing a bound only on the conditional
  entropies, even for large alphabets.

For conditioning on a rare event we also give a KL-based estimate
`KL_event`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Law

open Finset

variable {Ω A B C D : Type*}
variable (μ ν : Law Ω) (X : Ω → A) (Y : Ω → B)

/-- Total variation distance, as maximal excess probability of an event. -/
def TV : ℝ :=
  μ.prob (fun s => ν.weight s < μ.weight s) -
    ν.prob (fun s => ν.weight s < μ.weight s)

theorem sum_weight {t : Finset Ω} (h : μ.supp ⊆ t) :
    ∑ s ∈ t, μ.weight s = 1 := by
  simpa using (μ.avg_eq_sum (fun _ => (1 : ℝ)) h).symm

theorem TV_eq_sum {t : Finset Ω} (h : μ.supp ⊆ t) (k : ν.supp ⊆ t) :
    μ.TV ν = ∑ s ∈ t, (μ.weight s - min (μ.weight s) (ν.weight s)) := by
  rw [TV, prob_eq, prob_eq, avg_eq_sum _ _ h, avg_eq_sum _ _ k, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases e : ν.weight s < μ.weight s
  · simp [e, min_eq_right e.le]
  · simp [e, min_eq_left (not_lt.mp e)]

theorem overlap {t : Finset Ω} (h : μ.supp ⊆ t) (k : ν.supp ⊆ t) :
    ∑ s ∈ t, min (μ.weight s) (ν.weight s) = 1 - μ.TV ν := by
  rw [TV_eq_sum _ _ h k, sum_sub_distrib, sum_weight _ h, sub_sub_cancel]

theorem TV_comm : μ.TV ν = ν.TV μ := by
  classical
  have h : μ.supp ⊆ μ.supp ∪ ν.supp := subset_union_left
  have k : ν.supp ⊆ μ.supp ∪ ν.supp := subset_union_right
  rw [← sub_right_inj (a := (1 : ℝ)), ← overlap _ _ h k, ← overlap _ _ k h]
  exact sum_congr rfl fun _ _ => min_comm _ _

theorem TV_nonneg : 0 ≤ μ.TV ν := by
  classical
  rw [TV_eq_sum _ _ subset_union_left subset_union_right]
  exact sum_nonneg fun _ _ => sub_nonneg.mpr (min_le_left ..)

theorem TV_le_one : μ.TV ν ≤ 1 :=
  (sub_le_self _ (ν.prob_nonneg _)).trans (μ.prob_le_one _)

theorem prob_sub_le_TV (p : Ω → Prop) : μ.prob p - ν.prob p ≤ μ.TV ν := by
  classical
  have h : μ.supp ⊆ μ.supp ∪ ν.supp := subset_union_left
  have k : ν.supp ⊆ μ.supp ∪ ν.supp := subset_union_right
  rw [prob_eq, prob_eq, avg_eq_sum _ _ h, avg_eq_sum _ _ k, ← sum_sub_distrib, TV_eq_sum _ _ h k]
  refine sum_le_sum fun s _ => ?_
  by_cases e : p s
  · simp only [ite_eq_left e, smul_eq_mul, mul_one]
    exact sub_le_sub le_rfl (min_le_right ..)
  · simp [e]

theorem TV_map_le : (μ.map X).TV (ν.map X) ≤ μ.TV ν := by
  rw [TV, prob_map, prob_map]
  exact prob_sub_le_TV ..

theorem TV_self : μ.TV μ = 0 := sub_self _

theorem TV_triangle (ρ : Law Ω) : μ.TV ρ ≤ μ.TV ν + ν.TV ρ :=
  (sub_add_sub_cancel _ _ _).symm.trans_le
    (add_le_add (μ.prob_sub_le_TV ν _) (ν.prob_sub_le_TV ρ _))

theorem TV_eq_zero : μ.TV ν = 0 ↔ μ = ν := by
  refine ⟨fun h => ?_, fun h => h ▸ TV_self _⟩
  ext s
  rw [← prob_eq_weight, ← prob_eq_weight]
  exact le_antisymm (sub_nonpos.mp ((prob_sub_le_TV ..).trans_eq h))
    (sub_nonpos.mp ((prob_sub_le_TV ..).trans_eq ((TV_comm ..).trans h)))

/-! ## KL controls observables -/

/-- Variational bound in a convenient unnormalized form, cf. Gibbs inequality. -/
theorem KL_exp (h : μ.supp ⊆ ν.supp) (f : Ω → ℝ) :
    μ.avg f ≤ μ.KL ν + (ν.avg (fun s => Real.exp (f s)) - 1) := by
  let g s := ν.weight s * Real.exp (f s)
  rw [← sub_le_iff_le_add', KL, ent, ← avg_sub, ← avg_sub]
  calc
    _ ≤ ∑ s ∈ μ.supp, (g s - μ.weight s) := by
      apply sum_le_sum
      intro s hs
      have hp := mem_supp_pos.mp hs
      have hq := mem_supp_pos.mp (h hs)
      have e := Real.log_le_sub_one_of_pos (div_pos (mul_pos hq (Real.exp_pos (f s))) hp)
      rw [Real.log_div (by positivity) hp.ne', Real.log_mul hq.ne' (by positivity),
        Real.log_exp, le_sub_iff_add_le, le_div_iff₀ hp] at e
      simp only [g, smul_eq_mul]
      linarith only [e]
    _ ≤ _ := by
      rw [sum_sub_distrib, μ.total]
      exact sub_le_sub
        (sum_le_sum_of_subset_of_nonneg h
          (fun s _ _ => mul_nonneg (ν.nonneg s) (Real.exp_pos (f s)).le)) le_rfl

theorem KL_event (h : μ.supp ⊆ ν.supp) (p : Ω → Prop) {r : ℝ}
    (hp : ν.prob p ≤ Real.exp (-r)) : μ.prob p * r ≤ μ.KL ν + 1 := by
  classical
  rw [prob_eq, ← avg_mul_const]
  refine (μ.KL_exp ν h _).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ν.prob p * Real.exp r := by
      rw [sub_le_iff_le_add, prob_eq, ← avg_mul_const]
      conv => rhs; rhs; rw [← ν.avg_const 1]
      rw [← avg_add]
      exact ν.avg_mono fun s _ => by by_cases p s <;> simp [*]
    _ ≤ 1 := (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])

/-- Pinsker-type bound (not tracking the sharp constant). -/
theorem pinsker (h : μ.supp ⊆ ν.supp) : μ.TV ν ^ 2 ≤ μ.KL ν := by
  let t := μ.TV ν
  let p s := ν.weight s < μ.weight s
  classical
  let f s : ℝ := 2 * t * (if p s then 1 else 0) - t
  have e (ρ : Law Ω) : ρ.avg f = 2 * t * ρ.prob p - t := by
    rw [prob_eq]
    unfold f
    rw [avg_sub, avg_const_mul, avg_const]
  have b (s) : |f s| = t := by
    have := abs_of_nonneg (show 0 ≤ t from TV_nonneg ..)
    by_cases p s <;> simp [f, *, two_mul]
  have err : ν.avg (fun s => Real.exp (f s)) - 1 - ν.avg f ≤ t^2 := by
    rw [← ν.avg_const 1, ← avg_sub, ← avg_sub]
    refine ν.avg_le fun s _ => ?_
    rw [← b s, sq_abs]
    exact (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ((b s).trans_le (TV_le_one ..)))
  have gain : μ.avg f - ν.avg f = 2 * t^2 := by
    rw [e, e, sub_sub_sub_cancel_right, ← mul_sub, show μ.prob p - ν.prob p = t from rfl]
    ring
  change t^2 ≤ _
  linarith only [gain, err, μ.KL_exp ν h f]

theorem KL_eq_zero (h : μ.supp ⊆ ν.supp) : μ.KL ν = 0 ↔ μ = ν := by
  constructor
  · intro e
    have b := μ.pinsker ν h
    rw [e] at b
    exact (TV_eq_zero ..).mp (sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _)))
  · rintro rfl
    exact sub_self _

theorem MI_eq_avg_KL :
    μ.MI X Y = (μ.map Y).avg (fun b => ((μ.cond Y b).map X).KL (μ.map X)) := by
  rw [MI_eq, CE_eq_avg, H_eq_avg]
  simp only [KL, avg_sub, avg_map]
  rw [← avg_map μ Y (fun b => (μ.cond Y b).avg (fun s => -Real.log ((μ.map X).weight (X s)))),
    μ.disintegrate Y (fun _ s => -Real.log ((μ.map X).weight (X s)))]
  rfl

theorem supp_map_mono (h : μ.supp ⊆ ν.supp) : (μ.map X).supp ⊆ (ν.map X).supp :=
  μ.supp_map_subset X (fun _ hs => ν.mem_map X (h hs))

theorem avg_TV_cond :
    (μ.map Y).avg (fun b => ((μ.cond Y b).map X).TV (μ.map X)) ≤ Real.sqrt (μ.MI X Y) := by
  rw [MI_eq_avg_KL]
  refine Real.le_sqrt_of_sq_le ((sq_avg_le ..).trans (avg_mono _ fun b _ => pinsker _ _ ?_))
  exact supp_map_mono _ _ _ (supp_cond_subset ..)

/-- Comparing joint law to a product separates into marginal KL contributions and MI. -/
theorem KL_prod (p : Law A) (q : Law B)
    (hp : (μ.map X).supp ⊆ p.supp) (hq : (μ.map Y).supp ⊆ q.supp) :
    (μ.map (X ⊔ᵣ Y)).KL (p.prod q) =
      (μ.map X).KL p + (μ.map Y).KL q + μ.MI X Y := by
  simp only [KL, avg_map, MI, H, pair_apply, weight_prod]
  have e : μ.avg (fun s => -Real.log (p.weight (X s) * q.weight (Y s))) =
      μ.avg (fun s => -Real.log (p.weight (X s))) +
      μ.avg (fun s => -Real.log (q.weight (Y s))) := by
    rw [← avg_add]
    exact avg_congr fun s hs => by
      rw [Real.log_mul (mem_supp.mp (hp (μ.mem_map X hs)))
        (mem_supp.mp (hq (μ.mem_map Y hs))), neg_add]
  rw [e]
  ring

theorem supp_map_pair_subset_prod (p : Law A) (q : Law B)
    (hp : (μ.map X).supp ⊆ p.supp) (hq : (μ.map Y).supp ⊆ q.supp) :
    (μ.map (X ⊔ᵣ Y)).supp ⊆ (p.prod q).supp := by
  rw [supp_prod]
  exact μ.supp_map_subset _ (fun _ hs => mem_product.mpr
    ⟨hp (μ.mem_map X hs), hq (μ.mem_map Y hs)⟩)

theorem KL_self : μ.KL μ = 0 := sub_self _

theorem MI_eq_KL :
    μ.MI X Y = (μ.map (X ⊔ᵣ Y)).KL ((μ.map X).prod (μ.map Y)) := by
  rw [KL_prod _ _ _ _ _ (Subset.refl _) (Subset.refl _), KL_self, KL_self, add_zero, zero_add]

theorem MI_eq_zero :
    μ.MI X Y = 0 ↔ μ.map (X ⊔ᵣ Y) = (μ.map X).prod (μ.map Y) := by
  rw [MI_eq_KL, KL_eq_zero _ _ (supp_map_pair_subset_prod _ _ _ _ _
    (Subset.refl _) (Subset.refl _))]

theorem KL_uniformOn (t : Finset Ω) (ht : t.Nonempty) (h : μ.supp ⊆ t) :
    μ.KL (uniformOn t ht) = Real.log #t - μ.ent := by
  classical
  rw [KL]
  congr 1
  exact (avg_congr fun s hs => by
    rw [weight_uniformOn, ite_eq_left (h hs), Real.log_inv, neg_neg]).trans (μ.avg_const _)

/-! ## Common-part decomposition -/

/-- Convert nonnegative unnormalized weights to a scalar times a law. -/
private theorem unnormalized (fallback : Law Ω) (w : Ω → ℝ) (hw : ∀ s, 0 ≤ w s)
    (t : Finset Ω) (ht : ∀ s, w s ≠ 0 → s ∈ t) (r : ℝ) (hr : ∑ s ∈ t, w s = r) :
    ∃ ρ : Law Ω, ∀ s, r * ρ.weight s = w s := by
  have h0 : 0 ≤ r := hr ▸ sum_nonneg (fun s _ => hw s)
  rcases h0.eq_or_lt with e|h
  · refine ⟨fallback, fun s => ?_⟩
    rw [← e, zero_mul]
    by_contra hc
    exact hc ((sum_eq_zero_iff_of_nonneg (fun s _ => hw s)).mp (hr.trans e.symm)
      s (ht s (Ne.symm hc))).symm
  · refine ⟨ofWeights t (fun s => w s / r)
      (fun s hs => ht s (by rintro e; apply hs; rw [e, zero_div]))
      (fun s => div_nonneg (hw s) h.le)
      (by simp only [div_eq_mul_inv, ← sum_mul, hr, mul_inv_cancel₀ h.ne']), fun s => ?_⟩
    rw [weight_ofWeights, mul_div_cancel₀ _ h.ne']

theorem exists_coin (r : ℝ) (h : 0 ≤ r) (k : r ≤ 1) :
    ∃ p : Law Bool, p.weight true = r :=
  ⟨ofWeights univ (fun b => if b then r else 1 - r)
    (fun _ _ => mem_univ _)
    (fun _ => by split; exact h; exact sub_nonneg.mpr k)
    (by simp), rfl⟩

theorem avg_bool (p : Law Bool) (f : Bool → ℝ) :
    p.avg f = p.weight true * f true + p.weight false * f false := by
  rw [avg_eq_sum _ _ (subset_univ _)]
  simp

theorem weight_false (p : Law Bool) : p.weight false = 1 - p.weight true := by
  have h := p.sum_weight (subset_univ _)
  simp at h
  linarith

theorem ent_bool (p : Law Bool) : p.ent ≤ 1 := by
  rw [← p.H_id]
  refine (p.H_le_log_fintype id).trans ?_
  simp
  exact (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)

/-- Two binary mixtures with the same common component. -/
theorem tv_decomp :
    ∃ (p : Law Bool) (ρ σ : Bool → Law Ω), p.weight true = μ.TV ν ∧
      ρ false = σ false ∧ μ = p.bind ρ ∧ ν = p.bind σ := by
  classical
  obtain ⟨p,hp⟩ := exists_coin _ (TV_nonneg μ ν) (TV_le_one μ ν)
  let t := μ.supp ∪ ν.supp
  let w s := min (μ.weight s) (ν.weight s)
  have hw (s) : 0 ≤ w s := le_min (μ.nonneg _) (ν.nonneg _)
  have ht (s) (h : w s ≠ 0) : s ∈ t :=
    mem_union_left _ (mem_supp_pos.mpr ((lt_of_le_of_ne (hw s) (Ne.symm h)).trans_le
      (min_le_left ..)))
  have hs : ∑ s ∈ t, w s = p.weight false := by
    rw [weight_false, hp]
    exact overlap _ _ subset_union_left subset_union_right
  obtain ⟨ξ,hξ⟩ := unnormalized μ w hw t ht _ hs
  have aux (v : Law Ω) (hv : v.supp ⊆ t) (hwv : ∀ s, w s ≤ v.weight s) :
      ∃ ρ : Bool → Law Ω, ρ false = ξ ∧ v = p.bind ρ := by
    let g s := v.weight s - w s
    have gt (s) (h : g s ≠ 0) : s ∈ t :=
      hv (mem_supp_pos.mpr <| (hw s).trans_lt <|
        lt_of_le_of_ne (hwv s) (Ne.symm (sub_ne_zero.mp h)))
    have gs : ∑ s ∈ t, g s = p.weight true := by
      unfold g
      rw [sum_sub_distrib, hs, sum_weight v hv, weight_false, sub_sub_cancel]
    obtain ⟨ζ,hζ⟩ := unnormalized v g (fun s => sub_nonneg.mpr (hwv s)) t gt _ gs
    refine ⟨fun b => if b then ζ else ξ, rfl, ?_⟩
    ext s
    rw [weight_bind, avg_bool]
    change _ = p.weight true * ζ.weight s + p.weight false * ξ.weight s
    rw [hζ,hξ]
    exact (sub_add_cancel ..).symm
  obtain ⟨ρ,hρ,eρ⟩ := aux μ subset_union_left (fun _ => min_le_left ..)
  obtain ⟨σ,hσ,eσ⟩ := aux ν subset_union_right (fun _ => min_le_right ..)
  exact ⟨p,ρ,σ,hp,hρ.trans hσ.symm,eρ,eσ⟩

/-- Stability, with an additive 1 accounting for entropy of the mixture label.
Asymmetric: we only need an entropy bound on the support of the first law. -/
theorem CE_sub_le {K : ℝ} (h : ∀ v : Law Ω, v.supp ⊆ μ.supp → v.CE X Y ≤ K) :
    μ.CE X Y - ν.CE X Y ≤ μ.TV ν * K + 1 := by
  obtain ⟨p,ρ,σ,hp,hf,hμ,hν⟩ := tv_decomp μ ν
  rw [← hp, hμ, hν]
  refine (sub_le_sub (p.CE_bind_le ρ X Y) (p.le_CE_bind σ X Y)).trans ?_
  rw [add_sub_right_comm]
  refine add_le_add ?_ (ent_bool p)
  rw [← avg_sub, avg_bool, hf, sub_self, mul_zero, add_zero]
  rcases eq_or_ne (p.weight true) 0 with e|e
  · simp [e]
  refine mul_le_mul_of_nonneg_left ?_ (p.nonneg _)
  refine (sub_le_self _ (CE_nonneg ..)).trans (h _ fun s hs => ?_)
  rw [hμ]
  exact mem_supp_bind.mpr ⟨true, mem_supp.mpr e, hs⟩

theorem abs_CE_sub {K : ℝ} (h : ∀ v : Law Ω, v.CE X Y ≤ K) :
    |μ.CE X Y - ν.CE X Y| ≤ μ.TV ν * K + 1 := by
  rw [abs_sub_le_iff]
  refine ⟨μ.CE_sub_le ν X Y (fun v _ => h v), ?_⟩
  rw [TV_comm]
  exact ν.CE_sub_le μ X Y (fun v _ => h v)

/-! ## Charging evolving labels against information in a step

Intended for the backward argument. A label evolves depending on a fresh
digit. Under independence the new label entropy is roughly no smaller
(on average over digits). In fact the digit can carry information about
the state; here we pay a multiple of this MI, using that either label can
be encoded from the other at bounded cost.
-/

private theorem H_gain (h : ν.supp ⊆ μ.supp) {K : ℝ}
    (hK : ∀ v : Law Ω, v.supp ⊆ μ.supp → v.CE Y X ≤ K ∧ v.CE X Y ≤ K) :
    μ.H Y - μ.H X ≤ ν.H Y - ν.H X + (3 + K^2 * ν.KL μ) := by
  have a := μ.CE_sub_le ν Y X (fun v hv => (hK v hv).1)
  rw [TV_comm] at a
  have b := ν.CE_sub_le μ X Y (fun v hv => (hK v (hv.trans h)).2)
  unfold CE at a b
  have pen := mul_le_mul_of_nonneg_left (ν.pinsker μ h) (sq_nonneg K)
  linarith only [a, b, μ.H_pair_comm X Y, ν.H_pair_comm X Y, pen, sq_nonneg (ν.TV μ * K - 1)]

/-- If observing the digit, one can freeze it in the label. -/
theorem CE_adaptive (f : B → A → C) :
    μ.CE (fun s => f (Y s) (X s)) Y =
      (μ.map Y).avg (fun b => ((μ.cond Y b).map X).H (f b)) := by
  rw [CE_eq_avg]
  refine avg_congr fun b hb => ?_
  rw [H_map]
  exact H_congr fun s hs => by simp [((mem_supp_cond hb).mp hs).2]

/-- X state, Y digit. Given an ideal entropy step and two-way bounded
ambiguity, expected new label entropy given digit can only fall at a cost
charged to the information about the state in the digit, plus O(1). -/
theorem digit_step (before : A → C) (after : B → A → D) (K loss : ℝ)
    (ideal : (μ.map X).H before ≤
      (μ.map Y).avg (fun b => (μ.map X).H (after b)) + loss)
    (bounded : ∀ b ∈ (μ.map Y).supp, ∀ v : Law A, v.supp ⊆ (μ.map X).supp →
      v.CE (after b) before ≤ K ∧ v.CE before (after b) ≤ K) :
    μ.H (before ∘ X) ≤ μ.CE (fun s => after (Y s) (X s)) Y +
      loss + 3 + (1 + K^2) * μ.MI X Y := by
  let v := μ.map X
  let w b := (μ.cond Y b).map X
  have g := (μ.map Y).avg_mono (f := fun b => v.H (after b) - v.H before)
    (g := fun b => ((w b).H (after b) - (w b).H before) + (3 + K^2 * (w b).KL v))
    (fun b hb => v.H_gain _ before (after b)
      (supp_map_mono _ _ X (supp_cond_subset ..)) (bounded b hb))
  simp only [avg_sub, avg_const, avg_add, avg_const_mul, v, w] at g
  rw [← MI_eq_avg_KL, ← CE_adaptive, ← CE_adaptive μ X Y (fun _ => before)] at g
  have debit : μ.MI (fun s => before (X s)) Y ≤ μ.MI X Y :=
    MI_mono_left (.of_factors before (fun _ _ => rfl))
  rw [MI_eq] at debit
  unfold Function.comp
  linarith only [ideal, g, debit]

/-- To get the ideal estimate when a label includes a context X (e.g., digit
history and coarse cell), work on each conditional law given context. -/
theorem ideal_of_cond (π : Law C) (after : C → Ω → D) (loss : ℝ)
    (h : ∀ a ∈ (μ.map X).supp, (μ.cond X a).H Y ≤
      π.avg (fun c => (μ.cond X a).H (after c)) + loss) :
    μ.H (X ⊔ᵣ Y) ≤ π.avg (fun c => μ.H (X ⊔ᵣ after c)) + loss := by
  simp_rw [μ.H_pair_comm X, H_pair, avg_add, avg_const]
  rw [add_right_comm (π.avg _) (μ.H X) loss]
  refine add_le_add ?_ le_rfl
  simp only [CE_eq_avg]
  rw [π.avg_comm]
  conv => rhs; rhs; rw [← (μ.map X).avg_const loss]
  rw [← avg_add]
  exact (μ.map X).avg_mono h

/-! ## Some further variation estimates -/

theorem TV_le_iff {r : ℝ} : μ.TV ν ≤ r ↔ ∀ p, μ.prob p - ν.prob p ≤ r :=
  ⟨fun h p => (prob_sub_le_TV _ _ p).trans h, fun h => h _⟩

theorem two_mul_TV_eq_sum {t : Finset Ω} (h : μ.supp ⊆ t) (k : ν.supp ⊆ t) :
    2 * μ.TV ν = ∑ s ∈ t, |μ.weight s - ν.weight s| := by
  rw [two_mul]
  nth_rw 1 [TV_comm]
  rw [TV_eq_sum _ _ k h, TV_eq_sum _ _ h k, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [min_comm]
  rcases le_total (μ.weight s) (ν.weight s) with e|e
  · rw [min_eq_left e, abs_of_nonpos (sub_nonpos.mpr e)]
    ring
  · rw [min_eq_right e, abs_of_nonneg (sub_nonneg.mpr e)]
    ring

theorem norm_avg_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Ω → E) {C : ℝ} (h : ∀ s, s ∈ μ.supp ∨ s ∈ ν.supp → ‖f s‖ ≤ C) :
    ‖μ.avg f - ν.avg f‖ ≤ 2 * μ.TV ν * C := by
  classical
  let t := μ.supp ∪ ν.supp
  have i : μ.supp ⊆ t := subset_union_left
  have j : ν.supp ⊆ t := subset_union_right
  rw [two_mul_TV_eq_sum _ _ i j, sum_mul, avg_eq_sum _ _ i, avg_eq_sum _ _ j,
    ← sum_sub_distrib]
  refine norm_sum_le_of_le _ fun s hs => ?_
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h s (mem_union.mp hs)) (abs_nonneg _)

theorem avg_sub_le (f : Ω → ℝ)
    (h : ∀ s, s ∈ μ.supp ∨ s ∈ ν.supp → f s ∈ Set.Icc 0 1) :
    μ.avg f - ν.avg f ≤ μ.TV ν := by
  have b := μ.norm_avg_sub_le ν (fun s => f s - 1/2) (C := 1/2) (by
    intro s hs
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨h₁,h₂⟩ := h s hs
    constructor <;> linarith)
  rw [Real.norm_eq_abs, avg_sub, avg_sub, avg_const, avg_const, sub_sub_sub_cancel_right] at b
  linarith only [(le_abs_self _).trans b]

theorem TV_bind_le (p q : Ω → Law A) :
    (μ.bind p).TV (ν.bind q) ≤ μ.avg (fun s => (p s).TV (q s)) + μ.TV ν := by
  rw [TV_le_iff]
  intro P
  rw [prob_bind, prob_bind]
  refine (sub_add_sub_cancel _ (μ.avg (fun s => (q s).prob P)) _).symm.trans_le
    (add_le_add ?_ (μ.avg_sub_le ν _ (fun s _ => ⟨prob_nonneg .., prob_le_one ..⟩)))
  rw [← avg_sub]
  exact μ.avg_mono fun _ _ => prob_sub_le_TV ..

theorem TV_coupled (Y : Ω → A) :
    (μ.map X).TV (μ.map Y) ≤ μ.prob (fun s => X s ≠ Y s) := by
  classical
  rw [TV_le_iff]
  intro P
  rw [prob_map, prob_map, prob_eq, prob_eq, prob_eq, ← avg_sub]
  refine μ.avg_mono fun s _ => ?_
  by_cases h : X s = Y s
  · simp [h]
  · rw [ite_eq_left h]
    split <;> split <;> norm_num

theorem exists_coupling :
    ∃ v : Law (Ω × Ω), v.map Prod.fst = μ ∧ v.map Prod.snd = ν ∧
      v.prob (fun z => z.1 ≠ z.2) = μ.TV ν := by
  obtain ⟨p,ρ,σ,hp,hf,hμ,hν⟩ := tv_decomp μ ν
  let w : Bool → Law (Ω × Ω) := fun b =>
    if b then (ρ true).prod (σ true) else (ρ false).map (fun x => (x,x))
  have h1 : (p.bind w).map Prod.fst = μ := by
    rw [hμ]
    refine ext_avg fun f => ?_
    rw [avg_map, avg_bind, avg_bind]
    exact avg_congr fun b _ => by cases b <;> simp [w, avg_prod]
  have h2 : (p.bind w).map Prod.snd = ν := by
    rw [hν]
    refine ext_avg fun f => ?_
    rw [avg_map, avg_bind, avg_bind]
    exact avg_congr fun b _ => by cases b <;> simp [w, avg_prod, hf]
  refine ⟨_, h1, h2, le_antisymm ?_ (by rw [← h1, ← h2]; exact TV_coupled ..)⟩
  rw [prob_bind, ← hp, weight_eq]
  refine p.avg_mono fun b _ => ?_
  cases b
  · simp [w, prob]
  · exact prob_le_one ..

theorem TV_pi_le {ι : Type*} [Fintype ι] {T : ι → Type*}
    (p q : ∀ i, Law (T i)) :
    (pi p).TV (pi q) ≤ ∑ i, (p i).TV (q i) := by
  choose v hv₁ hv₂ hv using fun i => exists_coupling (p i) (q i)
  have h1 := pi_map v (fun _ => Prod.fst)
  have h2 := pi_map v (fun _ => Prod.snd)
  simp only [hv₁,hv₂] at h1 h2
  rw [← h1, ← h2]
  refine (TV_coupled ..).trans (((pi v).union_bound univ (fun i x => (x i).1 ≠ (x i).2)
    (fun x _ hx => ?_)).trans_eq ?_)
  · by_contra! h
    exact hx (funext (fun i => h i (mem_univ i)))
  · refine sum_congr rfl fun i _ => ?_
    rw [← hv i, ← pi_proj v i, prob_map]

theorem TV_iid_le (n : ℕ) : (μ.iid n).TV (ν.iid n) ≤ n * μ.TV ν :=
  (TV_pi_le ..).trans_eq (by simp)

end OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Law
