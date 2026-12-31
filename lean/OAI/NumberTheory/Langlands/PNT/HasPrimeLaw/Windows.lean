module

public import OAI.NumberTheory.Langlands.PNT.Operations
public import OAI.NumberTheory.Langlands.PNT.Size.MassBound

/-!
Quantitative and limiting prime laws on windows. Endpoints can vary with the parameter.
Use `HasPrimeLaw.mass_window` or `.total_window` for fixed windows translated by `t`,
and `HasPrimeLaw.mass_tendsto` or `.total_tendsto` for moving endpoints.
-/

public section

namespace OAI.NumberTheory.Langlands.PNT.HasPrimeLaw

open Filter Real Set
open scoped Topology

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Size ι} {w : ι → E} {d : E} {r : Rate}

lemma theta_exp_bound (h : HasPrimeLaw r S w d) :
    ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖S.theta w (exp t) - exp t • d‖ ≤ C * exp t * r.decay c t := by
  obtain ⟨c, hc, C, hC, he⟩ := h
  exact ⟨c, hc, C, hC, fun t ht => by simpa using he _ (one_le_exp_iff.mpr ht)⟩

lemma total_bound (h : HasPrimeLaw r S w d) :
    ∃ c > 0, ∃ C > 0, ∀ {a b : ℝ} {s : Set ℝ}, Window a b s → 0 ≤ a →
      ‖S.total w s - (exp b - exp a) • d‖ ≤
        C * exp b * r.decay c b + C * exp a * r.decay c a := by
  obtain ⟨c, hc, C, hC, he⟩ := h.theta_exp_bound
  exact ⟨c, hc, C, hC, fun hs ha => S.norm_total_window
    ((continuous_const.mul continuous_exp).mul (r.continuous c)) he hs ha⟩

variable {α : Type*} {l : Filter α}

omit [NormedSpace ℝ E] in
private lemma tendsto_err {f g : α → E} {D : α → ℝ} {y : E}
    (hg : Tendsto g l (𝓝 y)) (hD : Tendsto D l (𝓝 0)) (h : ∀ᶠ x in l, ‖f x - g x‖ ≤ D x) :
    Tendsto f l (𝓝 y) := by
  have he : Tendsto (fun x => f x - g x) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hD (Eventually.of_forall fun _ => norm_nonneg _) h)
  simpa only [sub_add_cancel, zero_add] using he.add hg

lemma theta_limit (h : HasPrimeLaw r S w d) :
    Tendsto (fun X : ℝ => X⁻¹ • S.theta w X) atTop (𝓝 d) := by
  obtain ⟨c, hc, C, -, he⟩ := h
  have hD : Tendsto (fun X => C * r.decay c (log X)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((r.tendsto hc).comp tendsto_log_atTop).const_mul C
  refine tendsto_err tendsto_const_nhds hD ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hx := zero_lt_one.trans_le hX
  have hh : X⁻¹ • S.theta w X - d = X⁻¹ • (S.theta w X - X • d) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hx.ne', one_smul]
  rw [hh, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx)]
  rw [inv_mul_le_iff₀ hx, ← mul_assoc, mul_comm X C]
  exact he X hX

lemma total_tendsto (h : HasPrimeLaw r S w d)
    {t a b : α → ℝ} {a' b' : ℝ} {s : α → Set ℝ}
    (ht : Tendsto t l atTop)
    (ha : Tendsto (fun x => a x - t x) l (𝓝 a')) (hb : Tendsto (fun x => b x - t x) l (𝓝 b'))
    (hs : ∀ᶠ x in l, Window (a x) (b x) (s x)) :
    Tendsto (fun x => exp (-t x) • S.total w (s x)) l (𝓝 ((exp b' - exp a') • d)) := by
  obtain ⟨c, hc, C, -, he⟩ := h.total_bound
  have hta : Tendsto a l atTop := by simpa using ha.add_atTop ht
  have htb : Tendsto b l atTop := by simpa using hb.add_atTop ht
  have hD : Tendsto (fun x =>
      C * exp (b x - t x) * r.decay c (b x) +
      C * exp (a x - t x) * r.decay c (a x)) l (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, add_zero] using
      ((hb.rexp.const_mul C).mul ((r.tendsto hc).comp htb)).add
        ((ha.rexp.const_mul C).mul ((r.tendsto hc).comp hta))
  refine tendsto_err ((hb.rexp.sub ha.rexp).smul tendsto_const_nhds) hD ?_
  filter_upwards [hs, hta.eventually (eventually_ge_atTop 0)] with x hx hx'
  have e (u : ℝ) : exp (u - t x) = exp (-t x) * exp u := by
    rw [sub_eq_add_neg, exp_add, mul_comm]
  rw [e, e, ← mul_sub, ← smul_smul, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (he hx hx') (exp_pos _).le).trans (le_of_eq ?_)
  ring

lemma total_window (h : HasPrimeLaw r S w d) (a b : ℝ) (s : ℝ → Set ℝ)
    (hs : ∀ t, Window (t+a) (t+b) (s t)) :
    Tendsto (fun t => exp (-t) • S.total w (s t)) atTop
      (𝓝 ((exp b - exp a) • d)) :=
  h.total_tendsto tendsto_id (by simp)
    (by simp) (Eventually.of_forall hs)

variable [CompleteSpace E]

lemma mass_bound (h : HasPrimeLaw r S w d) :
    ∃ c > 0, ∃ K > 0, ∀ {a b : ℝ} {s : Set ℝ}, Window a b s → 0 ≤ a →
      ‖S.mass w s - (b-a) • d‖ ≤ K * r.decay c a := by
  obtain ⟨c, hc, C, hC, he⟩ := h.theta_exp_bound
  exact ⟨c/2, by positivity, C * (154 + 4/c^2), by positivity,
    fun hs ha => S.norm_mass_window w r hc hC.le he hs ha⟩

lemma mass_tendsto (h : HasPrimeLaw r S w d)
    {a b : α → ℝ} {s : α → Set ℝ} {len : ℝ}
    (ha : Tendsto a l atTop) (hlen : Tendsto (fun x => b x - a x) l (𝓝 len))
    (hs : ∀ᶠ x in l, Window (a x) (b x) (s x)) :
    Tendsto (fun x => S.mass w (s x)) l (𝓝 (len • d)) := by
  obtain ⟨c, hc, K, -, he⟩ := h.mass_bound
  have hD : Tendsto (fun x => K * r.decay c (a x)) l (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using ((r.tendsto hc).comp ha).const_mul K
  refine tendsto_err (hlen.smul tendsto_const_nhds) hD ?_
  filter_upwards [hs, ha.eventually (eventually_ge_atTop 0)] with x hx hx'
  exact he hx hx'

lemma mass_window (h : HasPrimeLaw r S w d) (a b : ℝ) (s : ℝ → Set ℝ)
    (hs : ∀ t, Window (t+a) (t+b) (s t)) :
    Tendsto (fun t => S.mass w (s t)) atTop (𝓝 ((b-a) • d)) :=
  h.mass_tendsto (tendsto_id.atTop_add tendsto_const_nhds)
    (by simp) (Eventually.of_forall hs)

/-- Mertens with bounded error. -/
lemma mertens (h : HasPrimeLaw r S w d) :
    ∃ K : ℝ, ∀ X : ℝ, 1 ≤ X →
      ‖(∑ i ∈ S.through X, (S.L i / S.q i) • w i) - log X • d‖ ≤ K := by
  obtain ⟨c, -, K, -, he⟩ := h.mass_bound
  refine ⟨K * r.decay c 0, fun X hX => ?_⟩
  have hw : S.window (Ioc 0 (log X)) = S.through X := by
    ext i
    rw [S.mem_window bddAbove_Ioc, S.mem_through, mem_Ioc, and_iff_right (S.L_pos i),
      ← exp_le_exp, S.exp_L, exp_log (zero_lt_one.trans_le hX)]
  simpa only [Size.mass, hw, sub_zero] using he (Window.Ioc (log_nonneg hX)) le_rfl

end OAI.NumberTheory.Langlands.PNT.HasPrimeLaw
