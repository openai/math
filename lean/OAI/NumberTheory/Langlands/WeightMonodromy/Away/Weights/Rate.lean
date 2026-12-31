module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Elementary exponent comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open Real Filter
open scoped Topology

variable {M : Type*} {l : Filter M} {s f g : M → ℝ} {a b : ℝ}

/-- Finite growth exponent on scale s → ∞. -/
structure Rate (l : Filter M) (s f : M → ℝ) (a : ℝ) : Prop where
  large : Tendsto s l atTop
  pos : ∀ᶠ x in l, 0 < f x
  tendsto : Tendsto (fun x => log (f x) / s x) l (𝓝 a)

namespace Rate

lemma congr (h : Rate l s f a) (e : f =ᶠ[l] g) (hab : a = b) :
    Rate l s g b := by
  subst b
  exact ⟨h.large, h.pos.congr (e.mono fun _ e => by rw [e]),
    h.tendsto.congr' (e.mono fun _ e => by rw [e])⟩

lemma change_rate (h : Rate l s f a) (hab : a = b) : Rate l s f b :=
  hab ▸ h

lemma exp_rate (hs : Tendsto s l atTop)
    (h : Tendsto (fun x => f x / s x) l (𝓝 a)) :
    Rate l s (fun x => exp (f x)) a :=
  ⟨hs, .of_forall fun _ => exp_pos _, by simpa only [log_exp]⟩

lemma const (hs : Tendsto s l atTop) (ha : 0 < a) :
    Rate l s (fun _ => a) 0 :=
  ⟨hs, .of_forall fun _ => ha, tendsto_const_nhds.div_atTop hs⟩

lemma scale (hs : Tendsto s l atTop) : Rate l s s 0 :=
  ⟨hs, hs.eventually (eventually_gt_atTop _),
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hs⟩

lemma mul (h : Rate l s f a) (k : Rate l s g b) :
    Rate l s (fun x => f x * g x) (a + b) := by
  refine ⟨h.large, h.pos.mp (k.pos.mono fun _ y x => mul_pos x y),
    (h.tendsto.add k.tendsto).congr' ?_⟩
  filter_upwards [h.pos, k.pos] with x hx jx
  rw [log_mul hx.ne' jx.ne', add_div]

lemma div (h : Rate l s f a) (k : Rate l s g b) :
    Rate l s (fun x => f x / g x) (a - b) := by
  refine ⟨h.large, h.pos.mp (k.pos.mono fun _ y x => div_pos x y),
    (h.tendsto.sub k.tendsto).congr' ?_⟩
  filter_upwards [h.pos, k.pos] with x hx jx
  rw [log_div hx.ne' jx.ne', sub_div]

lemma inv (h : Rate l s f a) : Rate l s (fun x => (f x)⁻¹) (-a) := by
  simpa using (const h.large zero_lt_one).div h

lemma cmul (h : Rate l s f a) (hb : 0 < b) :
    Rate l s (fun x => b * f x) a := by
  simpa using (const h.large hb).mul h

lemma pow (h : Rate l s f a) (n : ℕ) :
    Rate l s (fun x => f x ^ n) (n * a) :=
  ⟨h.large, h.pos.mono fun _ h => pow_pos h _, by
    simpa only [log_pow, mul_div_assoc] using h.tendsto.const_mul (n : ℝ)⟩

lemma max (h : Rate l s f a) (k : Rate l s g b) :
    Rate l s (fun x => max (f x) (g x)) (max a b) := by
  refine ⟨h.large, h.pos.mono fun _ hx => hx.trans_le (le_max_left ..),
    (h.tendsto.max k.tendsto).congr' ?_⟩
  filter_upwards [h.pos, k.pos, h.large.eventually (eventually_gt_atTop 0)] with x hx jx hp
  rcases le_total (f x) (g x) with e | e
  · rw [max_eq_right e, max_eq_right (by gcongr)]
  · rw [max_eq_left e, max_eq_left (by gcongr)]

lemma between {u : M → ℝ} (h : Rate l s f a) (k : Rate l s g a)
    (lo : ∀ᶠ x in l, f x ≤ u x) (hi : ∀ᶠ x in l, u x ≤ g x) :
    Rate l s u a := by
  have hu := (h.pos.and lo).mono fun x hx => hx.1.trans_le hx.2
  have hp := h.large.eventually (eventually_gt_atTop 0)
  refine ⟨h.large, hu, tendsto_of_tendsto_of_tendsto_of_le_of_le' h.tendsto k.tendsto ?_ ?_⟩
  · filter_upwards [h.pos, lo, hp] with x hx lo hp; gcongr
  · filter_upwards [hu, hi, hp] with x hx hi hp; gcongr

lemma add (h : Rate l s f a) (k : Rate l s g b) :
    Rate l s (fun x => f x + g x) (Max.max a b) := by
  apply (h.max k).between ((h.max k).cmul zero_lt_two)
  · filter_upwards [h.pos, k.pos] with x hx jx
    exact max_le (by linarith) (by linarith)
  · exact .of_forall fun _ => (add_le_add (le_max_left ..) (le_max_right ..)).trans_eq
      (two_mul _).symm

lemma lt (h : Rate l s f a) (k : Rate l s g b) (e : a < b) :
    ∀ᶠ x in l, f x < g x := by
  filter_upwards [h.pos, k.pos, h.large.eventually (eventually_gt_atTop 0),
    h.tendsto.eventually_lt k.tendsto e] with x hx jx hp u
  exact (log_lt_log_iff hx jx).mp ((div_lt_div_iff_of_pos_right hp).mp u)

lemma le (h : Rate l s f a) (k : Rate l s g b) (e : a < b) :
    ∀ᶠ x in l, f x ≤ g x :=
  (h.lt k e).mono fun _ h => h.le

lemma at_top (h : Rate l s f a) (ha : 0 < a) : Tendsto f l atTop := by
  apply tendsto_atTop.2
  intro t
  obtain ⟨u, hu, hu'⟩ : ∃ u, t ≤ u ∧ 0 < u :=
    ⟨_, le_max_left t 1, zero_lt_one.trans_le (le_max_right ..)⟩
  exact ((const h.large hu').le h ha).mono fun _ hx => hu.trans hx

lemma ceil (h : Rate l s f a) (ha : 0 ≤ a) :
    Rate l s (fun x => (⌈f x⌉₊ : ℝ)) a := by
  refine h.between ((h.add (const h.large zero_lt_one)).change_rate (max_eq_left ha))
    (.of_forall fun _ => Nat.le_ceil _) ?_
  exact h.pos.mono fun _ h => (Nat.ceil_lt_add_one h.le).le

lemma ratio (hs : Tendsto s l atTop) (a b : ℝ) :
    Tendsto (fun x => (a * s x + b) / s x) l (𝓝 a) := by
  have h : Tendsto (fun x => a + b / s x) l (𝓝 (a + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hs)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with x hx
  rw [add_div, mul_div_cancel_right₀ _ hx.ne']

lemma exp_lin (hs : Tendsto s l atTop) (a b : ℝ) :
    Rate l s (fun x => exp (a * s x + b)) a :=
  exp_rate hs (ratio hs a b)

lemma pow_ceil (hs : Tendsto s l atTop) (ha : 0 ≤ a) (hb : 1 ≤ b) :
    Rate l s (fun x => b ^ ⌈a * s x⌉₊) (log b * a) := by
  have bp : 0 < b := by positivity
  have ht : Tendsto (fun x => (⌈a * s x⌉₊ : ℝ) / s x) l (𝓝 a) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (ratio hs a 0) (ratio hs a 1)
    · filter_upwards [hs.eventually (eventually_gt_atTop 0)] with x hx
      rw [add_zero]; gcongr; exact Nat.le_ceil _
    · filter_upwards [hs.eventually (eventually_gt_atTop 0)] with x hx
      gcongr
      exact (Nat.ceil_lt_add_one (by positivity)).le
  exact ⟨hs, .of_forall fun _ => pow_pos bp _,
    (ht.const_mul _).congr fun _ => by rw [log_pow]; ring⟩

end Rate
end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
