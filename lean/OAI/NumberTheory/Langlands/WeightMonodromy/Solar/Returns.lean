module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Harvest
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Tools

/-!
# Returns on an ordinary ticket

Using expansion of exponential-price moments, at a Single port get the
scaled log prices themselves. At any other port bound those logs above
by the realized exponential return in calibrated units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread MeasureTheory Filter Real
open scoped Topology

variable {R V : Type} [CommRing R] {A : Row Wires}

lemma Sound.zero [ThreadAPI] (O : Office R V) : Sound O (0 : Ticket R A) where
  good j := by rw [Ticket.zero_play]; exact Thermal.Raw.good_zero
  rank j := by simp

namespace Port

variable (P : Port R) (x y : Ticket R A)

def price (J : ℝ) (i : Index) (w : P.T.Sample i) : EReal :=
  P.T.price (x.play P) (y.play P) J i w

def energy (l : ℝ) : ℝ := dist (x.pt P) (y.pt P) ^ 2 / (2*l)

def yield (l t : ℝ) (i : Index) (w : P.T.Sample i) : ℝ :=
  t * (l*t) * (exp ((P.price x y (l*t) i w).toReal / (l*t)) - 1)

structure Moment (l t ε : ℝ) (i : Index) : Prop where
  finite (w : P.T.Sample i) : P.price x y (l*t) i w = ↑(P.price x y (l*t) i w).toReal
  int : Integrable (P.yield x y l t i) (P.T.μ i)
  close : |(∫ w, P.yield x y l t i w ∂(P.T.μ i)) - P.energy x y l| ≤ ε

variable {P x y} {l t ε : ℝ} {i : Index}

lemma yield_lower (hl : 0 < l) (ht : 0 < t) (w : P.T.Sample i) :
    -(t*(l*t)) ≤ P.yield x y l t i w := by
  unfold yield
  rw [mul_sub, mul_one]
  exact neg_le_sub_iff_le_add.mpr (le_add_of_nonneg_left (by positivity))

lemma Moment.upper (hl : 0 < l) (ht : 0 < t) (h : P.Moment x y l t ε i)
    (w : P.T.Sample i) :
    (t : EReal) * P.price x y (l*t) i w ≤ P.yield x y l t i w := by
  rw [h.finite, ← EReal.coe_mul, EReal.coe_le_coe_iff, Port.yield, mul_assoc]
  gcongr
  rw [mul_comm (l*t), ← div_le_iff₀ (by positivity : 0 < l*t)]
  linarith only [add_one_le_exp ((P.price x y (l*t) i w).toReal / (l*t))]

lemma Moment.single (h : P.Moment x y l t ε i) (hp : P.T.Single)
    (w : P.T.Sample i) :
    |P.yield x y l t i w - P.energy x y l| ≤ ε := by
  let := hp i
  have e : (∫ w, P.yield x y l t i w ∂(P.T.μ i)) = P.yield x y l t i w := by
    rw [show P.yield x y l t i = fun _ => P.yield x y l t i w from
      funext fun w' => by rw [Subsingleton.elim w' w]]
    simp
  rw [← e]
  exact h.close

end Port

namespace Office

variable {O : Office R V} {x y : Ticket R A} {l ε : ℝ}

lemma moment [ThreadAPI] (hx : Sound O x) (hy : Sound O y)
    (j : V) (hl : 0 < l) (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ᶠ i in omega.f, (O j).Moment x y l t ε i := by
  have e := (O j).M.expansion (hx.good j) (hy.good j)
  have x0 : rk ((O j).M.pt (x.play _)) = 0 := hx.rank j
  have y0 : rk ((O j).M.pt (y.play _)) = 0 := hy.rank j
  simp only [x0, y0, sub_self, zero_div, sub_zero] at e
  let Q := (O j).T.Q (x.play _) (y.play _)
  have g : Tendsto (fun t => t * (l*t) * (Q (l*t) - 1)) atTop (𝓝 ((O j).energy x y l)) := by
    have e' (a : ℝ) : a / (2*l) = a / 2 / l := by field_simp
    rw [Port.energy, e']
    refine ((e.comp (tendsto_id.const_mul_atTop hl)).div_const l).congr ?_
    intro t
    change ((l*t)^2 * (Q (l*t)-1))/l = _
    field_simp
  filter_upwards [eventually_gt_atTop 0, Metric.tendsto_nhds.mp g _ (half_pos he)]
    with t ht ht'
  have hj := mul_pos hl ht
  obtain ⟨C,hC⟩ := (O j).T.rawLaw.price_bounded (hx.good j) (hy.good j) hj
  have gg := ((O j).T.rawLaw.tendsto_Q (hx.good j) (hy.good j) hj).sub_const 1
    |>.const_mul (t * (l*t))

  filter_upwards [hC, Metric.tendsto_nhds.mp gg _ (half_pos he)] with i hi gi
  let p := (O j).price x y (l*t) i
  have finite (w) : p w = ↑(p w).toReal :=
    (EReal.coe_toReal ((hi w).2.trans_lt (EReal.coe_lt_top C)).ne
      ((EReal.bot_lt_coe _).trans_le (hi w).1).ne').symm
  have int : Integrable (fun w => exp ((p w).toReal / (l*t))) ((O j).T.μ i) := by
    have : Measurable p := (O j).T.rawLaw.measurable_price ..
    refine (integrable_const (exp (C / (l*t)))).mono'
      ((this.ereal_toReal.div_const _).exp.aestronglyMeasurable) (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    gcongr
    exact EReal.coe_le_coe_iff.mp (by rw [← finite]; exact (hi w).2)
  refine ⟨finite, ((int.sub (integrable_const _)).const_mul _), ?_⟩
  unfold Port.yield
  rw [integral_const_mul, integral_sub int (integrable_const _), integral_const,
    probReal_univ, one_smul, ← Real.dist_eq, ← add_halves ε]
  exact (dist_triangle _ _ _).trans (add_le_add gi.le ht'.le)

lemma yield_dom {t : ℝ} {i : Index} (hl : 0 < l) (ht : 0 < t)
    (h : O.star.Moment x y l t ε i)
    (j : V) (h' : (O j).Moment x y l t ε i) (w : (O j).T.Sample i) :
    (O j).yield x y l t i w ≤ O.star.energy x y l + ε := by
  obtain ⟨w'⟩ : Nonempty (O.star.T.Sample i) := inferInstance
  have e := h.single O.single w'
  apply le_trans _ (show O.star.yield x y l t i w' ≤ _ from by linarith only [(abs_le.mp e).2])
  unfold Port.yield
  gcongr
  exact EReal.coe_le_coe_iff.mp (by
    rw [← h.finite, ← h'.finite]
    exact O.dom_price ..)

lemma star_upper {t : ℝ} {i : Index} (hl : 0 < l) (ht : 0 < t)
    (h : O.star.Moment x y l t ε i)
    (j : V) (w : (O j).T.Sample i) :
    (t:EReal) * (O j).price x y (l*t) i w ≤ ↑(O.star.energy x y l + ε) := by
  obtain ⟨w'⟩ : Nonempty (O.star.T.Sample i) := inferInstance
  exact le_trans (mul_le_mul_of_nonneg_left (O.dom_price x y _ i j w w') (by positivity))
    ((h.upper hl ht w').trans (EReal.coe_le_coe_iff.mpr (yield_dom hl ht h O.base h w')))

lemma star_lower [ThreadAPI] (hx : Sound O x) (hy : Sound O y)
    (hl : 0 < l) (he : 0 < ε) :
    ∀ᶠ (t : ℝ) in atTop, ∀ᶠ i in omega.f, ∀ w,
      ↑(O.star.energy x y l - ε) ≤ (t:EReal) * O.star.price x y (l*t) i w := by
  let c := O.star.energy x y l - ε
  have h : Tendsto (fun t => t*(l*t) * (exp (c/t/(l*t)) - 1)) atTop (𝓝 c) := by
    have h' := (tendsto_exp_negSq (c*l)).comp (tendsto_id.const_mul_atTop hl)
      |>.div_const l
    rw [mul_div_cancel_right₀ _ hl.ne'] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    change (l*t)^2 * (exp (c*l / (l*t)^2) - 1) / l = _
    rw [show c*l / (l*t)^2 = c/t/(l*t) by field_simp]
    field_simp
  filter_upwards [eventually_gt_atTop 0, h.eventually
    (gt_mem_nhds (show c < O.star.energy x y l - ε/2 by unfold c; linarith)),
    moment hx hy O.base hl (half_pos he)] with t ht hc hi
  filter_upwards [hi] with i hi
  intro w
  change O.star.Moment .. at hi
  rw [hi.finite, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  rw [mul_comm, ← div_le_iff₀ ht, ← div_le_div_iff_of_pos_right (mul_pos hl ht),
    ← exp_le_exp]

  apply (show ∀ {a b : ℝ}, a-1 ≤ b-1 → a ≤ b from by intros; linarith)
  apply (mul_le_mul_iff_right₀ (mul_pos ht (mul_pos hl ht))).mp
  apply le_trans (le_of_lt hc)
  change _ ≤ O.star.yield x y l t i w
  linarith only [(abs_le.mp (hi.single O.single w)).1]

/-- Distances on certified tickets are largest at the generic port. -/
lemma dom_pt [ThreadAPI] (hx : Sound O x) (hy : Sound O y) (j : V) :
    dist (x.pt (O j)) (y.pt (O j)) ≤ dist (x.pt O.star) (y.pt O.star) := by
  have h : (O j).energy x y 1 ≤ O.star.energy x y 1 := by
    refine le_of_forall_pos_le_add (fun ε he => ?_)
    obtain ⟨t, ht, htj, hts⟩ := ((eventually_gt_atTop 0).and
      ((moment hx hy j zero_lt_one (half_pos he)).and
        (moment hx hy O.base zero_lt_one (half_pos he)))).exists
    obtain ⟨i, hj, hs⟩ := (htj.and hts).exists
    have e := integral_mono hj.int (integrable_const _)
      (yield_dom zero_lt_one ht hs j hj)
    rw [integral_const, probReal_univ, one_smul] at e
    linarith only [e, (abs_le.mp hj.close).1]
  unfold Port.energy at h
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    ((div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2*1)).mp h)

end Office

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
