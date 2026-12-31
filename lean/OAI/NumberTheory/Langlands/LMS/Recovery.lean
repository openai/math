module

public import OAI.NumberTheory.Langlands.LMS.Height.Rect
import OAI.NumberTheory.Langlands.LMS.Height.Adjust
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.RankedInterval
import OAI.NumberTheory.Langlands.Supermodular.Penalty
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.BTEnergy

/-!
# Recovery lemmas for height relaxation

Single-stage input to ultralimit recovery: extract direct sums from
points close to direct sums, without decreasing degree; find lamps near
slab points that nearly satisfy the lamp identity, with controlled degree loss.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open BTMetric _root_.Filter
open scoped Topology

variable {C : Ac} [Tensor C] [Rows C] {I : Type*} {n : I → ℝ} (S : Stage C n)
  {A B : Row C}

def cash (A : Row C) (r : ℝ) : S.G A := shift 0 r

lemma d_cash (A : Row C) (r : ℝ) : S.ht.d (S.cash A r) = 0 := by
  rw [cash, S.ht.d_shift, S.ht.d_zero, S.neutral.top_zero, mul_zero, EReal.coe_zero, add_zero]

lemma d_meet_join (x : S.G A) {m : S.G A} (hm : S.ht.d m = 0) :
    S.ht.d x ≤ S.ht.d (x ⊔ m) + S.ht.d (x ⊓ m) := by
  simpa only [hm, add_zero] using S.ht.supermod A x m

/-- Clamp on a cash interval. -/
lemma d_clamp (x : S.G A) (l r : ℝ) :
    S.ht.d x ≤ S.ht.d ((x ⊓ shift 0 r) ⊔ shift 0 l) := by
  have high : S.ht.d x ≤ S.ht.d (x ⊓ shift 0 r) :=
    (S.d_meet_join x (S.d_cash A r)).trans (add_le_of_nonpos_left (S.neutral.nonpos _))
  exact high.trans ((S.d_meet_join _ (S.d_cash A l)).trans
    (add_le_of_nonpos_right (S.neutral.nonpos _)))

variable (h : A.Same B)

lemma d_sum_prob (x : S.G A) (y : S.G B) :
    S.ht.d (S.G.sum h x y) = ↑(A.dim / h.sum.dim) * S.ht.d x +
      ↑(B.dim / h.sum.dim) * S.ht.d y := by
  have inv (u : EReal) : u = ↑(h.sum.dim⁻¹) * (↑h.sum.dim * u) := by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ h.sum.dim_ne_zero, EReal.coe_one, one_mul]
  have hp := (EReal.coe_pos.mpr (inv_pos.mpr h.sum.dim_pos)).le
  rw [inv (S.ht.d _), S.ht.d_sum, EReal.left_distrib_of_nonneg_of_ne_top hp (EReal.coe_ne_top _),
    ← mul_assoc, ← mul_assoc, ← EReal.coe_mul, ← EReal.coe_mul, inv_mul_eq_div, inv_mul_eq_div]

private lemma cash_sum (r : ℝ) :
    S.cash h.sum r = S.G.sum h (S.cash A r) (S.cash B r) := by
  unfold cash
  rw [S.G.sum_shift, S.G.sum_zero_zero]

private lemma interval_right {a : S.G A} {b b' : S.G B} {z : S.G h.sum}
    (lo : S.G.sum h a b ≤ z) (hi : z ≤ S.G.sum h a b') :
    ∃ b'', z = S.G.sum h a b'' := by
  have lo' := S.G.act_mono (.sumComm h) lo
  have hi' := S.G.act_mono (.sumComm h) hi
  rw [S.G.act_sumComm] at lo' hi'
  obtain ⟨b'', he⟩ := S.G.sum_interval _ lo' hi'
  exact ⟨b'', S.G.act_injective (.sumComm h) (he.trans (S.G.act_sumComm ..).symm)⟩

private lemma recover_box {l r : ℝ}
    {x : S.G A} (xl : S.cash A l ≤ x) (xr : x ≤ S.cash A r)
    {y : S.G B} (yl : S.cash B l ≤ y) (yr : y ≤ S.cash B r)
    {z : S.G h.sum} (zl : S.cash h.sum l ≤ z) (zr : z ≤ S.cash h.sum r) :
    ∃ a b, S.ht.d z ≤ S.ht.d (S.G.sum h a b) ∧
      dist (S.G.sum h a b) (S.G.sum h x y) ≤ dist z (S.G.sum h x y) := by
  rw [cash_sum] at zl zr
  let m := S.G.sum h (S.cash A r) (S.cash B l)
  have low : S.G.sum h (S.cash A l) (S.cash B l) ≤ z ⊓ m :=
    le_inf zl (S.G.sum_mono h (xl.trans xr) le_rfl)
  have high : z ⊔ m ≤ S.G.sum h (S.cash A r) (S.cash B r) :=
    sup_le zr (S.G.sum_mono h le_rfl (yl.trans yr))
  obtain ⟨a, ha⟩ := S.G.sum_interval h low (show z ⊓ m ≤ m from inf_le_right)
  obtain ⟨b, hb⟩ := S.interval_right h (show m ≤ z ⊔ m from le_sup_right) high
  refine ⟨a, b, ?_, ?_⟩
  · have dm : S.ht.d m = 0 := by simp [m, d_sum_prob, d_cash]
    simpa only [ha, hb, d_sum_prob, d_cash, mul_zero, zero_add, add_zero,
      add_comm] using S.d_meet_join z dm
  · have bd := BTMetric.dist_sup_add_dist_inf z m (S.G.sum h x y) m
    rw [ha, hb, dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at bd
    unfold m at bd
    rw [← S.G.sum_sup, ← S.G.sum_inf, sup_of_le_right xr, sup_of_le_left yl,
      inf_of_le_left xr, inf_of_le_right yl] at bd
    have := mul_le_mul_of_nonneg_left bd h.sum.dim_pos.le
    rw [mul_add, S.G.dist_sum_sq, S.G.dist_sum_sq, dist_self, dist_self] at this
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg,
      ← mul_le_mul_iff_right₀ h.sum.dim_pos, S.G.dist_sum_sq]
    linarith only [this]

theorem recover_split (x : S.G A) (y : S.G B) (z : S.G h.sum)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a b, S.ht.d z ≤ S.ht.d (S.G.sum h a b) ∧
      dist (S.G.sum h a b) (S.G.sum h x y) ≤ dist z (S.G.sum h x y) + ε := by
  obtain ⟨r, hr, hx, hy⟩ := ((eventually_ge_atTop 0).and
    (((Metric.tendsto_nhds.mp (tendsto_chop 0 x)) _ he).and
      ((Metric.tendsto_nhds.mp (tendsto_chop 0 y)) _ he))).exists
  obtain ⟨a, b, hd, close⟩ := S.recover_box h
    (le_chop ..) (chop_le 0 x hr) (le_chop ..) (chop_le 0 y hr) (le_chop ..) (chop_le 0 z hr)
  refine ⟨a, b, (S.d_clamp ..).trans hd,
    (dist_triangle ..).trans (add_le_add (close.trans ?_)
      ((S.G.dist_sum_le ..).trans (max_le hx.le hy.le)))⟩
  have eq : S.G.sum h (chop 0 x r) (chop 0 y r) = chop 0 (S.G.sum h x y) r := by
    rw [chop, chop, chop, S.G.sum_sup, S.G.sum_inf, S.G.sum_shift, S.G.sum_shift,
      S.G.sum_zero_zero]
  rw [eq]
  exact dist_chop_le ..

end OAI.NumberTheory.Langlands.LMS.Stage

namespace OAI.NumberTheory.Langlands.LMS

open Geometry.Langlands

open BTMetric _root_.Filter
open scoped Topology

variable {C : Ac} [Tensor C] [Rows C] {G : LMS C} {A : Row C}

private lemma cont_val {a b : G A} (h : a ≤ b) :
    Continuous (RankIcc.val : RankIcc h → G A) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero,
    tendsto_dist_iff_of_mem_Icc
      (Eventually.of_forall fun y => ⟨y.lower, y.upper⟩)
      (Eventually.of_forall fun _ => ⟨x.lower, x.upper⟩)]
  simp_rw [← RankIcc.rdist_eq_val, ← dist_eq_rdist]
  exact tendsto_iff_dist_tendsto_zero.mp tendsto_id

lemma opt_interval {a b : G A} (h : a ≤ b) (f : G A → EReal)
    (supm : Supermodular f) (usc : UpperSemicontinuous f)
    (bound : ∃ M : ℝ, ∀ y ∈ Set.Icc a b, f y ≤ M) :
    ∃ x ∈ Set.Icc a b, (∀ y ∈ Set.Icc a b, f y ≤ f x) ∧
      ∀ y ∈ Set.Icc a b, f x ≤ f y → y ≤ x := by
  have := BTMetric.rankCC (G A)
  have sf : Supermodular (f ∘ (RankIcc.val : RankIcc h → G A)) :=
    fun x y => supm x.val y.val
  obtain ⟨M, hm⟩ := bound
  obtain ⟨x, eq, greatest⟩ := (sf.opt (usc.comp (cont_val h))
    ⟨M, fun y => hm _ ⟨y.lower, y.upper⟩⟩).1
  change f x.val = ⨆ z : RankIcc h, f z.val at eq
  have top (y) (hy : y ∈ Set.Icc a b) : f y ≤ f x.val := by
    rw [eq]
    exact le_iSup (fun z : RankIcc h => f z.val) ⟨y, hy.1, hy.2⟩
  refine ⟨x.val, ⟨x.lower, x.upper⟩, top, ?_⟩
  intro y hy hxy
  change (⟨y, hy.1, hy.2⟩ : RankIcc h) ≤ x
  exact greatest (((top y hy).antisymm hxy).trans eq)

private lemma add_back {x y : EReal} {c : ℝ} (h : x + ↑c ≤ y + ↑c) : x ≤ y := by
  have := add_le_add h (le_refl ((-c : ℝ) : EReal))
  simpa only [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] using this

private lemma split_opt {a b c : EReal} (ha : a ≤ c) (hb : b ≤ c)
    (h : c + c ≤ a + b) (ft : c ≠ ⊤) (fb : c ≠ ⊥) : c ≤ a ∧ c ≤ b := by
  have l := h.trans (add_le_add le_rfl hb)
  have r := h.trans ((add_le_add ha le_rfl).trans_eq (add_comm ..))
  rw [← EReal.coe_toReal ft fb] at l r ⊢
  exact ⟨add_back l, add_back r⟩

private lemma pair_shift (x y : G A) (t : ℝ) :
    pairing x (shift y t) = pairing x y + t * rk x := by
  unfold pairing
  rw [dist_shift_left_sq, dist_shift_right_sq, G.rk_zero]
  ring

variable [G.Cone]

private lemma rank_scale (x : G A) {t : ℝ} (ht : 0 ≤ t) :
    rk (dilate t x) = t * rk x := by
  have := pairing_dilate_right (shift 0 1) x ht
  rw [pairing_comm, pairing_comm _ x, pair_shift, pair_shift] at this
  simpa using this

private lemma scalar_scale (A : Row C) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    dilate t (shift (0 : G A) s) = shift 0 (t * s) := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_shift_right_sq, rank_scale _ ht,
    rk_shift, G.mass, G.rk_zero, dist_dilate_zero _ ht, mul_pow, dist_shift_left_sq,
    G.rk_zero, G.mass, dist_self]
  ring

private lemma self_bound {y : G A} (hy : 0 ≤ y) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    dilate r y ≤ y := by
  have he : dist (0 ⊓ y) (y ⊓ y) = dist 0 y := by rw [inf_of_le_left hy, inf_idem]
  have eq := map_interp_of_dist_eq (f := fun x => x ⊓ y) (fun x z => dist_inf_right_le x z y) he r
  rw [inf_of_le_left hy, inf_idem, interp_zero_left y h0 h1] at eq
  exact inf_eq_left.mp eq

/-- Elementary lamp identity avoiding recognition: the half-scale of a
lamp is also its truncation to half height, by order and rank. Compute
the distance to the half-height constant by splitting at this meet. -/
lemma lamp_norm_sq {y : G A} (hy : IsLamp y) : dist y 0 ^ 2 = rk y := by
  have hp : 0 ≤ (1:ℝ) / 2 := by norm_num
  have hc := hy.tight
  rw [gap, G.rk_zero] at hc
  have hs : dilate (1/2) (shift (0 : G A) 1) = shift 0 (1/2) := by
    rw [scalar_scale _ hp, mul_one]
  have eq : dilate (1/2) y = y ⊓ shift 0 (1/2) := by
    have le := le_inf (self_bound hy.nonneg hp (by norm_num))
      ((BTCone.dilate_mono _ hy.le_one).trans_eq hs)
    by_contra ne
    have := rk_strictMono (le.lt_of_ne ne)
    rw [rank_scale _ hp] at this
    linarith only [this, hc]
  have split (u v : G A) :
      dist u v ^ 2 = dist (u ⊓ v) v ^ 2 + dist (u ⊓ v) u ^ 2 := by
    rw [dist_eq_d₂, d₂_sq, dist_eq_d₂, d₂_inf_sq, dist_eq_d₂, inf_comm, d₂_inf_sq,
      add_comm]
  have := split y (shift 0 (1/2))
  rw [← eq, dist_shift_right_sq, ← hs, dist_dilate _ _ hp, mul_pow,
    dist_shift_right_sq, G.mass, G.rk_zero, dist_dilate_self y hp, mul_pow, sq_abs] at this
  linarith only [this]

/-- For a homogeneous degree-like objective, some optimizer in the
unit slab is a lamp. Use the greatest optimizer and double both
halves, shifting the second. Supermodularity means neither can lose,
hence both must be smaller. Their average rank yields equality. -/
lemma opt_lamp (f : G A → EReal) (w : ℝ)
    (supm : Supermodular f) (usc : UpperSemicontinuous f)
    (z : f 0 = 0)
    (step : ∀ x t, f (shift x t) = f x + ↑(t * w))
    (double : ∀ x, f (dilate 2 x) = f x + f x)
    (bound : ∃ M : ℝ, ∀ y ∈ Set.Icc 0 (shift 0 1), f y ≤ M) :
    ∃ y, IsLamp y ∧ ∀ x ∈ Set.Icc 0 (shift 0 1), f x ≤ f y := by
  have he : (0 : G A) ≤ shift 0 1 := le_shift 0 zero_le_one
  obtain ⟨y, hy, opt, greatest⟩ := opt_interval he f supm usc bound
  refine ⟨y, ⟨hy.1, hy.2, ?_⟩, opt⟩
  have hhalf : (0:ℝ) ≤ 1/2 := by norm_num
  have hp : (0:ℝ) ≤ 2 := by norm_num
  let m : G A := shift 0 (1/2)
  let a := y ⊓ m
  let b := shift (y ⊔ m) (-(1/2))
  have cut {u} (lo : 0 ≤ u) (hi : u ≤ m) :
      dilate 2 u ∈ Set.Icc 0 (shift 0 1) := by
    refine ⟨(dilate_zero _).symm.trans_le (BTCone.dilate_mono _ lo),
      (BTCone.dilate_mono _ hi).trans_eq ?_⟩
    rw [show m = shift 0 (1/2) from rfl, scalar_scale _ hp]
    norm_num
  have ha := cut (u := a) (le_inf hy.1 (le_shift 0 hhalf)) inf_le_right
  have hb : dilate 2 b ∈ Set.Icc 0 (shift 0 1) := by
    apply cut
    · have : shift m (-(1/2)) = 0 := by rw [show m = shift 0 (1/2) from rfl, shift_shift, add_neg_cancel, shift_zero]
      exact this.symm.trans_le (shift_mono le_sup_right le_rfl)
    · have : y ⊔ m ≤ shift 0 1 := sup_le hy.2 (shift_mono le_rfl (by norm_num))
      exact (shift_mono this le_rfl).trans_eq (by rw [shift_shift]; unfold m; norm_num)
  have bd : f y ≤ f b + f a := by
    have := add_le_add (supm y m) (le_refl (((-(1/2)) * w : ℝ) : EReal))
    rw [show f m = _ from step _ _, z, zero_add, add_assoc, ← EReal.coe_add,
      ← add_mul, add_neg_cancel, zero_mul, EReal.coe_zero, add_zero, add_right_comm,
      ← step] at this
    exact this
  obtain ⟨M, hu⟩ := bound
  have top := ((hu y hy).trans_lt (EReal.coe_lt_top _)).ne
  have bot : f y ≠ ⊥ := by
    have := opt 0 ⟨le_rfl, he⟩
    rw [z] at this
    exact ne_bot_of_le_ne_bot (by simp) this
  obtain ⟨ob, oa⟩ := split_opt (opt _ hb) (opt _ ha)
    (by rw [double, double, add_add_add_comm]; exact add_le_add bd bd) top bot
  have la := rk_mono (greatest _ ha oa)
  have lb := rk_mono (greatest _ hb ob)
  rw [rank_scale _ hp] at la lb
  rw [show rk b = _ from rk_shift _ _, G.mass] at lb
  have eq := rk_sup_add_rk_inf y (shift 0 (1/2))
  rw [rk_shift, G.mass, G.rk_zero] at eq
  unfold a m at la
  unfold m at lb
  rw [gap, G.rk_zero]
  linarith only [eq, la, lb]

end OAI.NumberTheory.Langlands.LMS

namespace OAI.NumberTheory.Langlands.LMS.Stage

open Langlands

open Langlands.BTMetric

variable {C : Ac} [Tensor C] [Rows C] {I : Type*} {n : I → ℝ} (S : Stage C n)
  {A : Row C}

/-- Replace a point by a lamp, improving degree plus penalty reward.
In particular, when `x` nearly satisfies the lamp identity
`rk x = dist x 0 ^ 2`, choose the penalty large (but not too large) to
find a lamp nearby with nearly as good degree. -/
theorem recover_lamp {x : S.G A} (hx : x ∈ Set.Icc 0 (shift 0 1))
    (supm : Supermodular (pairing x)) {K : ℝ} (hk : 0 ≤ K) :
    ∃ y, IsLamp y ∧
      S.ht.d x + ↑(K * (dist x y ^ 2 - (rk x - dist x 0 ^ 2))) ≤ S.ht.d y := by
  let p y := K * (2 * pairing x y - rk y)
  let f y := S.ht.d y + ↑(p y)
  have sf : Supermodular f := by
    intro u v
    unfold f
    rw [add_add_add_comm, add_add_add_comm (S.ht.d (u ⊔ v))]
    refine add_le_add (S.ht.supermod A u v) ?_
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    unfold p
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [supm u v, rk_sup_add_rk_inf u v]) hk
  have usc := Height.usc_add (g := p) (S.ht.usc A)
    (continuous_const.mul ((continuous_const.mul
      (continuous_const.pairing continuous_id)).sub BTMetric.continuous_rk))
  have z : f 0 = 0 := by simp [f, p, S.ht.d_zero]
  have step y t : f (shift y t) = f y + ↑(t * (K * (2 * rk x - 1))) := by
    unfold f p
    rw [S.ht.d_shift, S.neutral.top_zero, mul_zero, EReal.coe_zero, add_zero,
      pair_shift, rk_shift, S.G.mass, add_assoc, ← EReal.coe_add]
    congr 2
    ring
  have doub y : f (dilate 2 y) = f y + f y := by
    unfold f
    have hp : p (dilate 2 y) = p y + p y := by
      have ht : (0 : ℝ) ≤ 2 := by norm_num
      unfold p
      rw [rank_scale _ ht, pairing_dilate_right _ _ ht]; ring
    rw [S.ht.d_dilate y (by norm_num), hp, EReal.coe_add,
      show (2 : ℝ) = 1 + 1 by norm_num, EReal.coe_add, EReal.coe_one]
    rw [EReal.right_distrib_of_nonneg (by simp) (by simp), one_mul, add_add_add_comm]
  have bound y (hy : y ∈ Set.Icc 0 (shift 0 1)) :
      f y ≤ ↑(K * (2 * (dist x 0 * dist 0 (shift (0 : S.G A) 1)))) := by
    refine (add_le_of_nonpos_left (S.neutral.nonpos _)).trans (EReal.coe_le_coe_iff.mpr ?_)
    apply mul_le_mul_of_nonneg_left _ hk
    have yd := dist_le_of_mem_Icc hy (show (0 : S.G A) ∈ _ from ⟨le_rfl, hy.1.trans hy.2⟩)
    have yr := rk_mono hy.1
    rw [S.G.rk_zero] at yr
    exact (sub_le_self _ yr).trans (mul_le_mul_of_nonneg_left
      ((le_trans (le_abs_self _) (abs_pairing_le x y)).trans
        (mul_le_mul_of_nonneg_left yd dist_nonneg)) (by norm_num))
  obtain ⟨y, hy, opt⟩ := opt_lamp f _ sf usc z step doub ⟨_, bound⟩
  refine ⟨y, hy, add_back (c := p y) ?_⟩
  have eq : K * (dist x y ^ 2 - (rk x - dist x 0 ^ 2)) + p y = p x := by
    unfold p
    rw [pairing_self, pairing, lamp_norm_sq hy]
    ring
  rw [add_assoc, ← EReal.coe_add, eq]
  exact opt x hx

end OAI.NumberTheory.Langlands.LMS.Stage
