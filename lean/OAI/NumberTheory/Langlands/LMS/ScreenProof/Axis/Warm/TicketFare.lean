module

public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Axis.PathWarm
public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Deck
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.LMS.TestGeometry

/-! # Charging after the rebase

Allow a negative longitudinal offset in a rebased ray. This doesn't
affect charges at tests because tests are orthogonal to the new axis.
Calculate them at infinity as limits of charges translated along the
old axis: for fixed travel time the quadratics converge, bracket the
charges, and the bracket shrinks with travel time.

At the gen head the limit is then homogeneous in test scale, so that
this charge is actually a pairing. Hence the new budget is the old one
(measured in increments at two degree-zero points).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ScreenProof.Axis.Warm

open EN _root_.Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}
  {S : Stage C n} {D : Axis S} {W : D.Warm} {T : Fleet W.L} {A : Row C}

structure Ticket (x : S.G A) (r : ℝ) (y : T.Token A) : Prop where
  comm : D.Commute x
  rides (p) {s : ℝ} (hs : 0 ≤ s) :
    (T p).solar (dilate s (y p)) = W.w p (S.sun p (dilate s x)) (-(r*s))

private def stop (D : Axis S) (m : Test A) (t : ℝ) :=
  coneAdd (dilate t (D A)) (m.eval S.G)

private def changeAt (D : Axis S) (p) (x : S.G A) (m : Test A) (t : ℝ) :=
  (S.sun p).J x (S.sun p (stop D m t)) - (S.sun p).J x (S.sun p (dilate t (D A)))

private def fare (p) (y : T.Token A) (m : Test A) :=
  (T p).solar.J (y p) (m.eval (W.L p))

private lemma bracket {o : ℝ → ℝ} {f g : ℝ → ℝ} {a}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 a))
    (h : ∀ s : ℝ, 0 < s → ∃ l u : ℝ → ℝ,
      Tendsto l atTop (𝓝 (f s)) ∧ Tendsto u atTop (𝓝 (g s)) ∧
      ∀ t, l t ≤ o t ∧ o t ≤ u t) :
    Tendsto o atTop (𝓝 a) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨s, hs, bs⟩ := ((eventually_gt_atTop 0).and (hf.eventually_const_lt hb)).exists
    obtain ⟨l, u, hl, _, bd⟩ := h s hs
    exact (hl.eventually_const_lt bs).mono fun t ht => ht.trans_le (bd t).1
  · obtain ⟨s, hs, bs⟩ := ((eventually_gt_atTop 0).and (hg.eventually_lt_const hb)).exists
    obtain ⟨l, u, _, hu, bd⟩ := h s hs
    exact (hu.eventually_lt_const bs).mono fun t ht => (bd t).2.trans_lt ht

private lemma quad {X : Type*} [MetricSpace X] [CAT0 X]
    (d : Tits X) (a b : X) {s : ℝ} (hs : 0 ≤ s) :
    -d.Q a b s = (dist (d.ray a s) a ^ 2 - dist (d.ray a s) b ^ 2) / (2*s) := by
  rw [d.dist_ray_base _ hs, mul_pow, dist_comm _ b, Tits.Q, ← neg_div, neg_sub]

variable [JTheory.{0}] [HaveHeight.{0,0}] {x : S.G A} {r : ℝ} {y : T.Token A}

private lemma stop_image (D : Axis S) (p) (m : Test A) {t : ℝ} (ht : 0 ≤ t) :
    S.sun p (stop D m t) = D.heat p (m.eval (S.sys p)) t := by
  have flat := D.flat_zero (S.ht.laws.split S.neutral (m.split S.G))
  simpa only [stop, Axis.heat, one_dilate, Solar.map_test] using
    ((flat p).2.ride ht zero_le_one).symm

omit [HaveHeight] in
lemma base_heat (D : Axis S) (p) (A : Row C) (t) :
    D.heat p (0 : S.sys p A) t = S.sun p (dilate t (D A)) :=
  (S.sun p).laws.dir_ray ..

private lemma cost (h : Ticket x r y) (p) (m : Test A) :
    Tendsto (changeAt D p x m) atTop (𝓝 (fare p y m)) := by
  let z := m.eval (W.L p)
  let e := (T p).solar.dir (y p)
  let f s := -e.Q 0 z s
  have hf : Tendsto f atTop (𝓝 (fare p y m)) := by
    rw [fare, (T p).solar.laws.J_eq]
    exact (e.tendsto_Q 0 z).neg
  have hg : Tendsto (fun s => f s + dist 0 z ^ 2 / (2*s)) atTop (𝓝 (fare p y m)) := by
    have lim : Tendsto (fun s => dist 0 z ^ 2 / (2*s)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    simpa using hf.add lim
  refine bracket hf hg fun s hs => ?_
  let a (t : ℝ) := S.sun p (dilate t (D A))
  let b t := S.sun p (stop D m t)
  let d := (S.sun p).dir x
  let u := S.sun p (dilate s x)
  let v t := d.ray (a t) s
  let L := W.w p u 0
  have near (t : ℝ) (ht : 0 ≤ t) : v t = D.heat p u t := h.comm p hs.le ht
  have meet (u v : S.sys p A) :
      Tendsto (fun t => dist (D.heat p u t) (D.heat p v t)) atTop
        (𝓝 (dist (W.w p u 0) (W.w p v 0))) := by
    simpa only [add_zero] using W.dist_w p u v 0 0
  have va : Tendsto (fun t => dist (v t) (a t)) atTop (𝓝 (dist L 0)) := by
    rw [← W.zero p A]
    refine (meet u 0).congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
    dsimp only
    rw [near t ht, base_heat]
  have vb : Tendsto (fun t => dist (v t) (b t)) atTop (𝓝 (dist L z)) := by
    rw [show z = _ from (W.test p m).symm]
    refine (meet u _).congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
    dsimp only
    rw [near t ht, ← stop_image D p m ht]
  have ab : Tendsto (fun t => dist (a t) (b t)) atTop (𝓝 (dist 0 z)) := by
    rw [show z = _ from (W.test p m).symm, ← W.zero p A]
    refine (meet 0 _).congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
    rw [base_heat, ← stop_image D p m ht]
  have lo : Tendsto (fun t => -d.Q (a t) (b t) s) atTop (𝓝 (f s)) := by
    have key : f s = (dist L 0 ^ 2 - dist L z ^ 2) / (2*s) := by
      dsimp only [f,e,z]
      rw [quad _ _ _ hs.le, (T p).solar.laws.dir_ray, h.rides p hs.le, W.test_shift]
    rw [key]
    simp_rw [quad _ _ _ hs.le]
    exact ((va.pow 2).sub (vb.pow 2)).div_const _
  refine ⟨_, _, lo, lo.add ((ab.pow 2).div_const _), fun t => ?_⟩
  have key : changeAt D p x m t = -d.busemann (a t) (b t) := by
    rw [← d.busemann_sub 0, changeAt, (S.sun p).laws.J_eq, (S.sun p).laws.J_eq]
    dsimp only [d, a, b]
    ring
  rw [key]
  exact ⟨neg_le_neg (d.busemann_le_Q _ _ hs), by linarith only [d.Q_le (a t) (b t) hs]⟩

omit [HaveHeight] in
private lemma gen_eq (D : Axis S) (x : S.G A) (m : Test A) (t) :
    changeAt D .gen x m t = pairing x (stop D m t) - pairing x (dilate t (D A)) := by
  simp only [changeAt, (S.sun .gen).laws.J_of_cone, S.sun_gen]

private lemma gen_fare (h : Ticket x r y) (m : Test A) :
    pairing (y .gen) (m.eval (T .gen).space) = fare .gen y m := by
  refine tendsto_nhds_unique (unscale ..) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with s hs
  change fare .gen y m = fare .gen y (m.scale s) / s
  refine tendsto_nhds_unique ?_ (((cost h .gen (m.scale s)).comp
    (tendsto_id.const_mul_atTop hs)).div_const s)
  refine (cost h .gen m).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have add : stop D (m.scale s) (s*t) = dilate s (stop D m t) := by
    rw [stop, stop, dilate_coneAdd _ _ hs.le, dilate_dilate _ hs.le ht,
      m.dilate_eval _ hs.le]
    rfl
  change changeAt D .gen x m t = changeAt D .gen x (m.scale s) (s*t) / s
  rw [gen_eq, gen_eq, add, ← dilate_dilate _ hs.le ht, pairing_dilate_right _ _ hs.le,
    pairing_dilate_right _ _ hs.le, ← mul_sub, mul_div_cancel_left₀ _ hs.ne']

private lemma spent (h : Ticket x r y) {c : ℝ} (low : S.ht.h x ≤ c)
    (m : Test A) (s : Finset I) :
    |∑ i ∈ s, n i * T.excess y m i| ≤ c := by
  let P i z := n i * ((S.R i).J x (S.R i z) - pairing x z)
  have lim (i) : Tendsto (fun t => P i (stop D m t) - P i (dilate t (D A))) atTop
      (𝓝 (n i * T.excess y m i)) := by
    rw [Fleet.excess, gen_fare h]
    refine (((cost h (.loc i) m).sub (cost h .gen m)).const_mul (n i)).congr fun t => ?_
    rw [gen_eq]
    unfold changeAt P
    change n i * (((S.R i).J x (S.R i _) - (S.R i).J x (S.R i _)) - _) = _
    ring
  have pos (z) : 0 ≤ ∑ i ∈ s, P i z :=
    Finset.sum_nonneg fun i _ => mul_nonneg (S.pos i).le
      (sub_nonneg.mpr ((S.R i).laws.pairing_le ..))
  have bd {z} (hz : S.ht.d z = 0) : ∑ i ∈ s, P i z ≤ c :=
    EReal.coe_le_coe_iff.mp ((S.ht.laws.support S.neutral S.pos s x hz).trans low)
  refine le_of_tendsto (tendsto_finsetSum s fun i _ => lim i).abs ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have a := d_dilate (D.d A) ht
  have b : S.ht.d (stop D m t) = 0 := by
    refine (S.neutral.nonpos _).antisymm ?_
    unfold stop
    refine le_trans ?_ (S.ht.laws.add_le ..)
    rw [a, S.ht.laws.split S.neutral (m.split _), zero_add]
  rw [Finset.sum_sub_distrib]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (pos _)).trans (bd b),
    (sub_le_self _ (pos _)).trans (bd a)⟩

lemma Ticket.budget (h : Ticket x r y) {c : ℝ} (low : S.ht.h x ≤ c) :
    T.Budget n y c := by
  classical
  refine ⟨fun m s => (abs_le.mp (spent h low m s)).2, fun m i => ?_⟩
  simpa using (abs_le.mp (spent h low m {i})).1

end OAI.NumberTheory.Langlands.LMS.ScreenProof.Axis.Warm
