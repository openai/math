module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure
import OAI.NumberTheory.Langlands.BandMeasure
import OAI.NumberTheory.Langlands.RootDiscrMono

/-!
# Pressure estimates: numerical choices

Use the log parameter r from the desired price bounds. Put z = exp r,
choose pressure parameter X = z³⁶ and mark at level (order × slope) z²⁴.
The error is then tiny in order units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

open Real NumberField Filter

/-- Choice of final price constant c. -/
structure Enough (C B c : ℝ) : Prop where
  base : 1 ≤ C
  big : 10 ^ 14 * C ≤ c
  minimum : 100 ≤ c
  above : B ≤ c
  growth {r} : c ≤ r → 4 * r ^ 8 ≤ exp r

lemma exists_enough (C B : ℝ) (h : 1 ≤ C) : ∃ c, Enough C B c := by
  have g : ∀ᶠ r in atTop, 4 * r ^ 8 ≤ exp r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_exp_div_pow_atTop 8).eventually (eventually_ge_atTop 4)] with r hr h4
    exact (le_div_iff₀ (by positivity)).mp h4
  obtain ⟨c, hc⟩ := eventually_atTop.mp
    (((eventually_ge_atTop (10 ^ 14 * C)).and (eventually_ge_atTop 100)).and
      ((eventually_ge_atTop B).and g))
  obtain ⟨⟨h1,h2⟩,h3,-⟩ := hc c le_rfl
  exact ⟨c, h, h1, h2, h3, fun hr => (hc _ hr).2.2⟩

variable {K : GField} {p : Nat.Primes}

namespace Query

structure Setup (q : Query K) (p : Nat.Primes) (C B c r m : ℝ) : Prop
    extends Enough C B c, Ink.Params p c q.D q.w q.J q.s r m where
  levels : q.X = exp r ^ 36
  piecesM : q.M = exp m

def layer (q : Query K) (r : ℝ) := q.w * q.u * exp r ^ 24

def tiny (q : Query K) (r : ℝ) := K.d * q.w / exp r ^ 8

variable {q : Query K} {C B c r m : ℝ}

lemma d_pos (K : GField) : (0 : ℝ) < K.d := by
  rw [← K.card_G]; exact_mod_cast Nat.card_pos

lemma u_pos (q : Query K) : 0 < q.u := exp_pos _

private lemma le_pow {x : ℝ} (h : 1 ≤ x) {n : ℕ} (hn : 1 ≤ n) : x ≤ x ^ n :=
  (pow_one x).symm.trans_le (pow_le_pow_right₀ h hn)

namespace Setup

variable (h : q.Setup p C B c r m)
include h

lemma r_one : 1 ≤ r := (by norm_num : (1:ℝ) ≤ 100).trans (h.minimum.trans h.large)
lemma m_ge : 0 ≤ m := (log_nonneg (one_le_rootDiscr K)).trans h.root

lemma z_ge : 100 ≤ exp r := h.minimum.trans
  (h.large.trans (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp r)))
lemma z_one : 1 ≤ exp r := le_trans (by norm_num) h.z_ge

lemma z_X : exp r < q.X := by
  rw [h.levels]
  exact lt_of_lt_of_le (by nlinarith only [h.z_ge])
    (pow_le_pow_right₀ h.z_one (by decide : 2 ≤ 36))

lemma X1 : 1 ≤ q.X := h.z_one.trans h.z_X.le

lemma logX : log q.X = 36 * r := by rw [h.levels, log_pow, log_exp]; norm_num

lemma v_nonneg : 0 ≤ q.v := by
  rw [v, h.logX, h.piecesM, log_exp]
  have := log_nonneg (one_le_rootDiscr K)
  have := h.m_ge
  have := h.r_one
  positivity

lemma v_le : q.v ≤ 36 * (m + r) := by
  rw [v, h.logX, h.piecesM, log_exp]
  linarith only [h.root, h.m_ge]

lemma ready {V : Type} {n : V → ℝ} {R : AR n} {d : Desk R}
    {Cs : (v : V) → Canvas d K p v} {v : Bool → V}
    (hone : v true = v false ∨ ∃ g, ∀ ⦃s l⦄, (s, l) ∈ q.J → l = g)
    (hfit : ∀ i, (Cs (v i)).phase.cost q.x ≤ q.D)
    (hwide : ∀ i, q.w * (Cs (v i)).phase.L ≤ q.D)
    (hL : ∀ i, exp (Cs (v i)).phase.L ≤ q.X) : q.Ready Cs v B where
  pos := h.w_pos
  short := h.short
  count := by rw [h.piecesM]; exact one_le_exp h.m_ge
  pieces := by rw [h.piecesM]; exact h.pieces
  one := hone
  fit := hfit
  wide := hwide
  large := by linarith only [h.z_ge, h.z_X]
  above := by linarith only [h.above, h.large, add_one_le_exp r, h.z_X]
  prime := hL
  budget := by
    rw [h.levels]
    apply le_trans _ (pow_le_pow_right₀ h.z_one (by decide : 2 ≤ 36))
    nlinarith only [h.v_le, h.cap, add_one_le_exp r, h.z_ge]
  width := lt_of_le_of_lt ((div_le_iff₀' h.w_pos).mpr h.width) h.z_X

lemma w_layer : q.w * q.u * exp r ≤ q.layer r :=
  mul_le_mul_of_nonneg_left (le_pow h.z_one (by decide)) (mul_nonneg h.w_pos.le q.u_pos.le)

lemma layer_pos : 0 < q.layer r :=
  mul_pos (mul_pos h.w_pos q.u_pos) (pow_pos (exp_pos _) _)

lemma layer_T : 2 * q.layer r ≤ q.T := by
  have hw := h.w_pos; have hu := q.u_pos
  rw [layer, T, h.levels,
    show exp r ^ 36 * q.w * q.u = exp r ^ 12 * (q.w * q.u * exp r ^ 24) by ring]
  gcongr
  exact le_trans (le_trans (by norm_num) h.z_ge) (le_pow h.z_one (by decide))

lemma tiny_pos : 0 < q.tiny r :=
  div_pos (mul_pos (d_pos K) h.w_pos) (pow_pos (exp_pos _) _)

lemma tiny_le : q.tiny r ≤ K.d * q.w * exp (-r) := by
  have hw := h.w_pos
  rw [tiny, exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (exp_pos _) (le_pow h.z_one (by decide))

lemma band_mass : q.J.mass ≤ K.d := by
  have h' := Band.mass_mono h.short
  rw [Band.mass_Ico, K.card_G, sub_sub_cancel, max_eq_left (by norm_num)] at h'
  linarith only [h', d_pos K]

lemma x_mass : q.x.mass ≤ K.d * q.w := by
  rw [x, Band.mass_profile, max_eq_left h.w_pos.le, mul_comm]
  exact mul_le_mul_of_nonneg_right h.band_mass h.w_pos.le

lemma cost : q.J.cost ≤ K.d * q.u :=
  (Band.cost_le h.short).trans (mul_le_mul_of_nonneg_right h.band_mass q.u_pos.le)

lemma slack_le : q.slack ≤ K.d * q.w ^ 2 * q.u / exp r ^ 2 := by
  have hw := h.w_pos; have hu := q.u_pos
  have hx : 0 < q.X := (exp_pos r).trans h.z_X
  have ht : 0 < q.T := mul_pos (mul_pos hx hw) hu
  have ha : area q.x.mass q.T q.T ≤ K.d * q.w * q.T := by
    unfold area
    exact mul_le_mul_of_nonneg h.x_mass (sub_le_self _ (by positivity)) q.x.mass_nonneg ht.le
  calc
    _ ≤ K.d * q.w * q.T / q.X ^ 10000 :=
      div_le_div_of_nonneg_right ha (pow_nonneg hx.le _)
    _ ≤ K.d * q.w * q.T / q.X ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ h.X1 (by decide))
    _ = K.d * q.w ^ 2 * q.u / q.X ^ 2 := by unfold T; field_simp
    _ ≤ _ := by gcongr; exact h.z_X.le

private lemma coeff : r + C * (q.v + log q.X ^ 8) + 1 ≤ c * (m + r ^ 8) := by
  have hC := h.base; have hm := h.m_ge; have hr := h.r_one
  rw [h.logX]
  have h1 : r + 1 ≤ 2 * (m + r ^ 8) := by
    linarith only [le_pow hr (by decide : 1 ≤ 8), hm, hr]
  have h2 : q.v + (36 * r) ^ 8 ≤ 10 ^ 13 * (m + r ^ 8) := by
    linarith only [h.v_le, le_pow hr (by decide : 1 ≤ 8), hr, hm]

  have h3 : 2 + 10 ^ 13 * C ≤ c := by linarith only [h.big, hC]
  linear_combination h1 + C * h2 + (m + r ^ 8) * h3

lemma price (D' : ℝ) (hw' : q.D ≤ D' + q.w * r) :
    q.full C ≤ D' * q.w * q.J.cost + c * K.d * q.w ^ 2 * q.u * (m + r ^ 8) := by
  have hw := h.w_pos; have hu := q.u_pos
  have hr := h.r_one; have hJ := q.J.cost_nonneg
  have hs := h.slack_le.trans (div_le_self (by positivity) (one_le_pow₀ h.z_one))
  rw [full, mul_add, show q.w ^ 2 * (q.D / q.w * q.J.cost) =
    q.D * q.w * q.J.cost by field_simp]
  linear_combination q.w * q.J.cost * hw' + q.w ^ 2 * r * h.cost +
    hs + K.d * q.w ^ 2 * q.u * h.coeff

lemma full_le : q.full C ≤ K.d * q.w ^ 2 * q.u * exp r ^ 2 := by
  have hw := h.w_pos; have hu := q.u_pos; have hr := h.r_one
  have ha : q.D ≤ q.w * exp r + q.w * r := h.width.trans (by simp; positivity)
  apply (h.price _ ha).trans
  have hc4 : c ≤ exp r / 4 := by
    linarith only [h.large, le_pow hr (by decide : 1 ≤ 8), h.growth h.large]
  have h2 : c * (m + r ^ 8) ≤ exp r / 4 * (2 * exp r) := by
    have hm := h.m_ge
    apply mul_le_mul hc4 _ (by positivity) (by positivity)
    linarith only [h.cap, h.growth h.large, exp_pos r]
  have h3 : exp r + c * (m + r ^ 8) ≤ exp r ^ 2 := by
    nlinarith only [h2, h.z_ge]
  linear_combination q.w ^ 2 * exp r * h.cost + K.d * q.w ^ 2 * q.u * h3

lemma small :
    10 * q.full C / q.layer r + 3 * q.x.mass * q.layer r / q.T ≤ q.tiny r / 4 := by
  have hw := h.w_pos; have hu := q.u_pos; have hl := h.layer_pos
  have ht : 0 < q.T := (by positivity : 0 < 2 * q.layer r).trans_le h.layer_T
  calc
    _ ≤ 10 * (K.d * q.w ^ 2 * q.u * exp r ^ 2) / q.layer r +
        3 * (K.d * q.w) * q.layer r / q.T := by
      gcongr
      · exact h.full_le
      · exact h.x_mass
    _ ≤ _ := by
      have hd := d_pos K
      rw [layer, T, h.levels, tiny]
      field_simp

      have : 100 ≤ exp r ^ 4 := h.z_ge.trans (le_pow h.z_one (by decide))
      have hten := one_le_pow₀ (n := 10) h.z_one
      linarith only [hten, mul_le_mul_of_nonneg_right this (zero_le_one.trans hten)]

lemma leak_price {k y u : ℝ} (hk : 0 ≤ k) (hk' : k ≤ q.w * q.u * exp r)
    (hy : y ≤ K.d * q.D) (eu : u = q.w * q.u / exp r ^ 3) :
    q.fine + k * (k * q.tiny r / u + q.tiny r) + u * y ≤
      q.D * q.w * q.J.cost + K.d * q.w ^ 2 * q.u * exp (-r) := by
  have hw := h.w_pos; have hu := q.u_pos; have hm := h.tiny_pos; have hd := d_pos K
  have hp : 0 < u := eu.symm ▸ (by positivity : 0 < q.w * q.u / exp r ^ 3)
  rw [fine, mul_add, show q.w ^ 2 * (q.D / q.w * q.J.cost) =
    q.D * q.w * q.J.cost by field_simp, add_assoc, add_assoc, add_assoc]
  apply add_le_add le_rfl
  calc
    _ ≤ q.w ^ 2 * (K.d * q.u / exp r ^ 2) +
        K.d * q.w ^ 2 * q.u / exp r ^ 2 +
        q.w * q.u * exp r * (q.w * q.u * exp r * q.tiny r / u + q.tiny r) +
        u * (K.d * (q.w * exp r)) := by
      simp only [add_assoc]
      gcongr
      · exact h.z_X.le
      · exact h.slack_le
      · exact hy.trans (mul_le_mul_of_nonneg_left h.width hd.le)
    _ ≤ _ := by
      rw [eu, tiny, exp_neg]
      field_simp

      have a := pow_le_pow_right₀ h.z_one (by decide : 4 ≤ 5)
      have b : 1 ≤ exp r ^ 5 := one_le_pow₀ h.z_one
      have c' := mul_le_mul_of_nonneg_right h.z_ge (zero_le_one.trans b)
      linarith only [a, b, c']

lemma margin {L D' : ℝ} (hL : 0 < L) (hL' : L ≤ r)
    (hw' : q.w * L ≤ D') (hd : D' + c * q.w * (m + r) ≤ q.D) :
    ∃ W, D' + q.w * L < W ∧ W ≤ q.D ∧ q.Margin C L W := by
  have hw := h.w_pos; have hm := h.m_ge; have hr := h.r_one; have hc := h.base
  have h1 : L + C * q.v < c * (m + r) := by
    have h2 : 1 + 36 * C < c := by linarith only [h.big, h.base]
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right h2 (by positivity))
    linear_combination hL' + C * h.v_le + hm
  have h3 : D' + q.w * L < q.D - C * q.w * q.v := by
    linarith only [hd, mul_lt_mul_of_pos_left h1 hw]
  obtain ⟨W, hW, hW'⟩ := exists_between h3
  have hv := h.v_nonneg
  exact ⟨W, hW, hW'.le.trans (sub_le_self _ (by positivity)),
    (hw'.trans (le_add_of_nonneg_right (by positivity))).trans hW.le,
    lt_sub_iff_add_lt.mp hW'⟩

lemma higher {s : ℝ} (hs : r ≤ s) :
    (q.tune (exp s ^ 36)).Setup p C B c s m :=
  ⟨h.toEnough, { h.toParams with
    large := h.large.trans hs
    anchor := h.anchor.trans hs
    width := h.width.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs) h.w_pos.le)
    cap := h.cap.trans (exp_le_exp.mpr hs) }, rfl, h.piecesM⟩

lemma motion_small {x : ℝ}
    (hmove : (7 * q.layer r)^2 * x ≤ 1022 * q.T * q.full C) :
    x ≤ q.tiny r / 4 := by
  have hl := h.layer_pos
  have ht : 0 < q.T := lt_of_lt_of_le (by positivity) h.layer_T
  refine (mul_le_mul_iff_right₀ (show 0 < (7 * q.layer r)^2 by positivity)).mp ?_
  refine hmove.trans ((mul_le_mul_of_nonneg_left h.full_le (by positivity)).trans ?_)
  have hw := h.w_pos; have hu := q.u_pos; have hd := d_pos K
  rw [layer, T, tiny, h.levels]
  field_simp
  have : 100 ≤ exp r ^ 2 := h.z_ge.trans (le_pow h.z_one (by decide))
  linarith only [this]

end Setup
end Query
end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure
