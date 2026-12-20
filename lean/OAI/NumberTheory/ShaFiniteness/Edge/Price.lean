module

public import OAI.NumberTheory.ShaFiniteness.Edge.Interface
public import OAI.NumberTheory.ShaFiniteness.Edge.Shift
public import OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra
public import OAI.NumberTheory.ShaFiniteness.Flags.Rare

/-!
# Priced rays and approximate gate covariance
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR Ops Real

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} (T : TensorModel s) {u : Param} (p : Packet u) (q : V → Key u)

def R := T.phi (fun v => root s.meter p (q v))

def E (e) := T.phi (fun v => point s.meter p (q v) e)

lemma phi_bit : T.phi (fun _ => bit s.meter p) = bit s.meter p := by
  obtain ⟨c,_,hc⟩ := bit_ch s.meter p
  rw [←hc, T.law.diag]

lemma R_eq : R T p q = cadd (E T p q 0) (bit s.meter p) := by
  unfold R E
  simp_rw [fun v => split s.meter p (q v) 0]
  rw [T.phi_add (Finset.disjoint_coe.mpr p.disj) (fun _ => base_ch ..) (fun _ => bit_ch ..),
    phi_bit]

lemma base_dist : dist (R T p q) (E T p q 0) = 1 := by
  rw [R_eq, dist_cadd_left, bit_size _ _ s.normalized]

lemma phi_gate (g : Gate) {x y : V → s.X} {a : ℝ}
    (h : ∀ v, dist (s.meter.act g (x v)) (y v) ≤ a) :
    dist (s.meter.act g (T.phi x)) (T.phi y) ≤ a := by
  rw [← T.law.act]
  refine (T.law.lip ..).trans ((Finset.sum_le_sum (fun v _ =>
    mul_le_mul_of_nonneg_left (h v) (s.w_pos v).le)).trans_eq ?_)
  rw [← Finset.sum_mul, s.w_sum, one_mul]

lemma translate (i : Vertex u) : ∃ g : Gate,
    dist (s.meter.act g (R T p q)) (R T p q) ≤ 1/u.P^10000 ∧
    ∀ e, dist (s.meter.act g (E T p q e)) (E T p q (e - dir i)) ≤ 1/u.P^10000 := by
  obtain ⟨g, hb, hg⟩ := gate p i
  have hbit : s.meter.act g (bit s.meter p) = bit s.meter p := by
    rw [bit, s.meter.act_f_eq _ p.b.balanced, funext hb]
  have pointwise (v e) : dist (s.meter.act g (point s.meter p (q v) e))
      (point s.meter p (q v) (e - dir i)) ≤ 1/u.P^10000 := by
    rw [point, point, s.meter.act_f_eq _ (p.balanced_tag ..), s.meter.dist_f]
    refine (mul_le_mul_of_nonneg_left (T.tensor.dist_read_le ((p.balanced_tag ..).gate _)
      (p.balanced_tag ..) (hg (q v) e)) u.ratio_pos.le).trans ?_
    rw [s.normalized, ← Param.g]
    money
  refine ⟨g, phi_gate T g (fun v => ?_), fun e => phi_gate T g (fun v => pointwise v e)⟩
  nth_rw 1 [split s.meter p (q v) 0]
  unfold Meter.act at hbit ⊢
  rw [gateAct_cadd, hbit, split s.meter p (q v) (0 - dir i)]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self, add_zero]
  exact pointwise v 0

lemma radius (i : Vertex u) :
    1 - 1/u.P^2000 ≤ dist (R T p q) (E T p q (dir i)) := by
  obtain ⟨g, hr, he⟩ := translate T p q i
  have h := dist_triangle4 (R T p q) (s.meter.act g (R T p q))
    (s.meter.act g (E T p q (dir i))) (E T p q 0)
  rw [base_dist, dist_comm (R ..), dist_gateAct] at h
  specialize he (dir i)
  rw [sub_self] at he
  have : 1 / u.P^10000 + 1 / u.P^10000 ≤ 1/u.P^2000 := by money
  linarith

lemma digit (e) : T.digit q p e = u.h * (
    pair (E T p q e) (s.meter.f u p.full) - pair (E T p q e) (s.meter.f u p.m)) := by
  unfold E point Meter.f
  rw [T.dilate]
  have eq (x y : s.X) : u.h * pair (dil u.ratio x) (dil u.ratio y) = pair x y := by
    rw [pair_dil_left u.ratio_pos.le, pair_dil_right u.ratio_pos.le,
      ← mul_assoc u.ratio, ← sq, u.ratio_sq, mul_inv_cancel_left₀ u.h_pos.ne']
  rw [mul_sub, eq, eq]
  rfl

lemma full : s.meter.f u p.full = cadd (s.meter.f u p.m) (s.meter.f u p.b) :=
  s.meter.f_prod _ p.full.balanced

lemma base_pair :
    pair (E T p q 0) (s.meter.f u p.full) = pair (E T p q 0) (s.meter.f u p.m) := by
  have on : T.block.On p.m.bits (E T p q 0) :=
    T.phi_on (fun _ => base_ch ..)
  have h := T.block.pair_rect (Finset.disjoint_coe.mpr p.disj)
    on (T.block.on_zero _) (T.ch_on (s.meter.ch_f u p.m.balanced p.m.dep))
    (T.ch_on (s.meter.ch_f u p.b.balanced p.b.dep))
  rw [full]
  simpa using h

lemma digit_le (e) : |T.digit q p e| ≤ u.h * dist (E T p q e) (E T p q 0) := by
  have h := four_point (E T p q e) (E T p q 0) (s.meter.f u p.full) (s.meter.f u p.m)
  have k := four_point (E T p q 0) (E T p q e) (s.meter.f u p.full) (s.meter.f u p.m)
  have d : dist (s.meter.f u p.full) (s.meter.f u p.m) = 1 := by
    rw [full, dist_cadd_left]
    exact bit_size s.meter p s.normalized
  rw [dist_comm] at k
  rw [d, base_pair] at h k
  rw [digit, abs_mul, abs_of_pos u.h_pos]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) u.h_pos.le

lemma digit_small (i j : Vertex u)
    (h : dist (E T p q (dir i)) (E T p q (dir j)) ≤ 2/u.P^6) :
    |T.digit q p (dir i - dir j)| ≤ 1/u.P^4 := by
  obtain ⟨g, -, hg⟩ := translate T p q j
  have tri := dist_triangle4 (E T p q (dir i - dir j)) (s.meter.act g (E T p q (dir i)))
    (s.meter.act g (E T p q (dir j))) (E T p q 0)
  rw [dist_gateAct] at tri
  have hj := hg (dir j)
  rw [sub_self] at hj
  have b := tri.trans (add_le_add (add_le_add ((dist_comm ..).trans_le (hg (dir i))) h) hj)
  refine (digit_le ..).trans ((mul_le_mul_of_nonneg_left b u.h_pos.le).trans ?_)
  money

end OAI.NumberTheory.ShaFiniteness.Edge
