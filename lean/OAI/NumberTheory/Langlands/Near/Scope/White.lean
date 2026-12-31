module

import Mathlib.NumberTheory.Padics.ProperSpace
public import OAI.NumberTheory.Langlands.Near.Scope

/-!
# Annular fixed points: interior dominant digit
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands.FF B

variable {p : ℕ} [Fact p.Prime]
namespace Scope
variable (D : Scope p)

def Inside := Set.Ioo D.a (D.b*p)

lemma in_mem {s} (hs : s ∈ D.Inside) : s ∈ D.I := ⟨hs.1.le, hs.2.le⟩

lemma one_inside : 1 ∈ D.Inside := ⟨D.one, D.top⟩

variable [Theory]

private lemma peak {x} (hx : D.turn x = D.view x) :
    ∃ s ∈ D.Inside, gauss s x = ‖x‖ := by
  have pair (s) (hs : s ∈ D.J) : gauss (s*p) x = gauss s x := by
    rw [← D.gauss_turn hs, hx]
    exact gauss_res hs x
  rw [B.norm_Icc]
  rcases le_total (gauss D.a x) (gauss (D.b*p) x) with h|h
  · exact ⟨_, ⟨D.ab, D.upper.trans D.top⟩,
      (pair _ ⟨D.ab.le, le_rfl⟩).symm.trans (max_eq_right h).symm⟩
  · exact ⟨_, ⟨D.one.trans D.gap, mul_lt_mul_of_pos_right D.ab (p_pos p)⟩,
      (pair _ ⟨le_rfl, D.ab.le⟩).trans (max_eq_left h).symm⟩

private lemma flat_digit {u : Fl p} {c : ℚ_[p]} {R} (hr : 0 < R)
    (h : ‖c • teich p D.I u‖ ≤ R) {s} (hs : s ∈ D.Inside)
    (hm : R ≤ gauss s (c • teich p D.I u)) :
    ‖c‖ = R ∧ ‖u‖ = 1 := by
  have e (r) (hr : r ∈ D.I) : gauss r (c • teich p D.I u) = ‖c‖ * ‖u‖ ^ r := by
    rw [gauss_smul, gauss_teich hr _ False.elim]
  rw [e s (D.in_mem hs)] at hm
  have hu : 0 < ‖u‖ := by
    rw [norm_pos_iff]
    rintro rfl
    rw [norm_zero, Real.zero_rpow (D.I.pos (D.in_mem hs)).ne', mul_zero] at hm
    exact hr.not_ge hm
  have hc := pos_of_mul_pos_left (hr.trans_le hm) (Real.rpow_nonneg hu.le s)
  have bound (r) (hr : r ∈ D.I) : ‖c‖ * ‖u‖ ^ r ≤ R :=
    (e r hr).symm.trans_le ((gauss_le_norm _ hr).trans h)
  have b (r) (hr : r ∈ D.I) : ‖u‖ ^ r ≤ ‖u‖ ^ s :=
    le_of_mul_le_mul_left ((bound r hr).trans hm) hc
  have hi : ‖u‖ = 1 := by
    by_contra hn
    have hab := (D.one.trans D.top).le
    rcases lt_or_gt_of_ne hn with hn|hn
    · exact (b _ ⟨le_rfl, hab⟩).not_gt (Real.rpow_lt_rpow_of_exponent_gt hu hn hs.1)
    · exact (b _ ⟨hab, le_rfl⟩).not_gt (Real.rpow_lt_rpow_of_exponent_lt hn hs.2)
  refine ⟨?_, hi⟩
  simpa only [hi, Real.one_rpow, mul_one] using le_antisymm (bound _ (D.in_mem hs)) hm

variable [Estimates]

theorem white {x} (hx : D.turn x = D.view x) (hx0 : x ≠ 0) :
    ∃ (c : ℚ_[p]) (u : Snow p), ‖c‖ = ‖x‖ ∧ ‖u.val‖ = 1 ∧
      ∀ s ∈ D.Inside, gauss s (x - c • ice D.I u) < ‖x‖ := by
  have hp := norm_pos_iff.mpr hx0
  obtain ⟨S, a, h, ha⟩ := exists_approx_bounded x hp
  let c (i : ℤ) := (p : ℚ_[p]) ^ i
  let f (i) := c i • teich p D.I (a i)
  have low {s} (hs : s ∈ D.Inside) : x - ∑ j ∈ S, f j ∈ gaussBall s hp :=
    (gauss_le_norm _ (D.in_mem hs)).trans_lt ha
  obtain ⟨r, hr, hm⟩ := peak D hx
  obtain ⟨i, hi, hk⟩ : ∃ i ∈ S, ‖x‖ ≤ gauss r (f i) := by
    by_contra! hn
    have hsum : ∑ j ∈ S, f j ∈ gaussBall r hp := sum_mem hn
    have hlast := (gaussBall r hp).add_mem (low hr) hsum
    rw [sub_add_cancel] at hlast
    exact hm.not_lt hlast
  obtain ⟨hc, hu⟩ := flat_digit D hp (h i hi).2 hr hk
  refine ⟨c i, ⟨a i, hu.le⟩, hc, hu, fun s hs => ?_⟩
  have rest : ∑ j ∈ S.erase i, f j ∈ gaussBall s hp := by
    apply sum_mem
    intro j hj
    change gauss s (f j) < ‖x‖
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    by_contra! hn
    have eq := And.left (flat_digit D hp (h j hj).2 hs hn) |>.trans hc.symm
    rw [norm_zpow, norm_zpow, Padic.norm_p] at eq
    exact hne (zpow_right_injective₀ (inv_pos.mpr (p_pos p))
      (inv_lt_one_of_one_lt₀ (one_lt_p p)).ne eq)
  have hlast := (gaussBall s hp).add_mem (low hs) rest
  rw [Finset.sum_erase_eq_sub hi, ← add_sub_assoc, sub_add_cancel] at hlast
  exact hlast

omit [Estimates] in
/-- Comparing the Frobenius images of a leading digit at any interior radius. -/
theorem grey {x} (hx : D.turn x = D.view x) {u : Snow p} {c : ℚ_[p]}
    (h : ∀ s ∈ D.Inside, gauss s (x - c • ice D.I u) < ‖c‖) :
    ∃ s ∈ D.J, gauss s (ice D.J (u^p) - ice D.J u) < 1 := by
  obtain ⟨s, h₁, h₂⟩ := exists_between D.ab
  have hs : s ∈ D.J := ⟨h₁.le, h₂.le⟩
  have hs₁ : s ∈ D.Inside := ⟨h₁, (h₂.trans D.upper).trans D.top⟩
  have hs₂ : s*p ∈ D.Inside :=
    ⟨(D.one.trans D.gap).trans (mul_lt_mul_of_pos_right h₁ (p_pos p)),
      mul_lt_mul_of_pos_right h₂ (p_pos p)⟩
  let y := x - c • ice D.I u
  have hlt : gauss s (D.view y - D.turn y) < ‖c‖ :=
    (gauss_sub ..).trans_lt (max_lt
      ((gauss_res hs _).trans_lt (h _ hs₁))
      ((D.gauss_turn hs _).trans_lt (h _ hs₂)))
  unfold y at hlt
  rw [map_sub, map_sub, map_smul, map_smul, D.view_ice, D.turn_ice, hx,
    sub_sub_sub_cancel_left, ← smul_sub, gauss_smul] at hlt
  exact ⟨s, hs, lt_of_not_ge fun h' => hlt.not_ge (le_mul_of_one_le_right (norm_nonneg _) h')⟩

private lemma test {K : Region} [K.IsBounded] {s} (hs : s ∈ K)
    {u v : Snow p} (h : gauss s (ice K u - ice K v) < 1) :
    ‖u - v‖ < 1 := by
  have he := (gauss_le_norm _ hs).trans (ice_error K (u-v) v)
  rw [sub_add_cancel] at he
  by_contra! hn
  have hi : gauss s (ice K (u-v)) < 1 := by
    rw [show ice K (u-v) =
      (ice K u - ice K v) - (ice K u - (ice K (u-v) + ice K v)) by abel]
    exact (gauss_sub ..).trans_lt (max_lt h (he.trans_lt (err_small p)))
  rw [gauss_ice K hs] at hi
  exact hi.not_ge (Real.one_le_rpow hn (K.pos hs).le)

open Filter Topology in
omit [Theory] [Estimates] in
private lemma dark {u : Snow p} (h : ‖u^p - u‖ < 1) :
    ∃ v : Snow p, v^p = v ∧ ‖u - v‖ < 1 := by
  let f (n : ℕ) := u ^ p ^ n
  have hp := (Fact.out : p.Prime).one_lt
  have d (n) : dist (f (n+1)) (f n) = ‖u^p - u‖ ^ p ^ n := by
    rw [dist_eq_norm, ← norm_pow, sub_pow_char_pow, ← pow_mul, ← pow_succ']
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (u := f)
    (cauchySeq_of_le_geometric _ 1 h fun n => by
      rw [dist_comm, d, one_mul]
      exact pow_le_pow_of_le_one (norm_nonneg _) h.le (Nat.lt_pow_self hp).le)
  refine ⟨v, tendsto_nhds_unique (hv.pow p) ?_, ?_⟩
  · simpa only [Function.comp_def, f, pow_succ, pow_mul] using
      hv.comp (tendsto_add_atTop_nat 1)
  rw [← dist_eq_norm, dist_comm]
  refine (IsUltrametricDist.isClosed_ball u 1).mem_of_tendsto hv (Eventually.of_forall fun n => ?_)
  change dist (f n) u < 1
  induction n with
  | zero => simp [f]
  | succ n ih =>
    refine (dist_triangle_max ..).trans_lt (max_lt ?_ ih)
    rw [d]
    exact pow_lt_one₀ (norm_nonneg _) h (by positivity)

variable [Theta] [ScalarTheory]

omit [Estimates] in
private lemma constant {u : Snow p} (hu : u^p = u) :
    ∃ d : ℚ_[p], ice D.I u = algebraMap _ _ d := by
  obtain ⟨d, hd⟩ := fixed_frob (ice _ u) (by
    refine (phi_teich _ (fun _ => u.property)).trans ?_
    rw [zpow_one]
    exact congrArg (ice _) hu)
  exact ⟨d, (res_teich _ (fun _ => u.property)).symm.trans
    ((congrArg (peer p D.I) hd.symm).trans ((peer p D.I).commutes _))⟩

lemma soften {x} (hx : D.turn x = D.view x) (hx0 : x ≠ 0) :
    ∃ d : ℚ_[p], ‖x - algebraMap _ _ d‖ < ‖x‖ := by
  obtain ⟨c, u, hc, -, h⟩ := D.white hx hx0
  obtain ⟨s, hs, hlt⟩ := D.grey hx (u := u) (c := c) (by rwa [hc])
  obtain ⟨v, hv, hd⟩ := dark (test hs hlt)
  obtain ⟨b, -, hb, hb'⟩ := ice_gap p D.I (norm_nonneg _) hd
  obtain ⟨d, he⟩ := constant D hv
  refine ⟨c*d, ?_⟩
  let y := algebraMap ℚ_[p] (Glass p D.I) (c*d)
  have hy : D.turn (x - y) = D.view (x - y) := by
    rw [map_sub, map_sub, hx]; simp [y]
  obtain ⟨r, hr, hm⟩ := peak D hy
  refine hm.symm.trans_lt ?_
  have e : x - y = (x - c • ice D.I u) + c • (ice _ u - ice _ v) := by
    rw [he, smul_sub, ← add_sub_assoc, sub_add_cancel, Algebra.smul_def, ← map_mul]
  rw [e]
  refine (gauss_add ..).trans_lt (max_lt (h _ hr) ?_)
  rw [gauss_smul, hc]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hx0)
    ((gauss_le_norm _ (D.in_mem hr)).trans_lt ((hb' _ _ le_rfl).trans_lt hb))

theorem fixed {x} (hx : D.turn x = D.view x) :
    ∃ d : ℚ_[p], algebraMap _ _ d = x := by
  let i := algebraMap ℚ_[p] (Glass p D.I)
  have h0 : (0 : ℚ_[p]) ∈ Metric.closedBall 0 ‖x‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have hi : Continuous (fun c => ‖x - i c‖) := by unfold i; fun_prop
  obtain ⟨c, -, h⟩ := (isCompact_closedBall ..).exists_isMinOn ⟨_, h0⟩ hi.continuousOn
  have hmin : ‖x - i c‖ ≤ ‖x‖ := by simpa using h h0
  refine ⟨c, (sub_eq_zero.mp ?_).symm⟩
  by_contra hn
  obtain ⟨d, hd⟩ := D.soften (by rw [map_sub, map_sub, hx]; simp) hn
  rw [sub_sub, ← map_add] at hd
  refine hd.not_ge (h ?_)
  rw [Metric.mem_closedBall, dist_zero_right, ← norm_algebraMap' (Glass p D.I)]
  change ‖i (c + d)‖ ≤ _
  rw [← sub_sub_cancel x (i _)]
  rw [← dist_eq_norm]
  refine (dist_triangle_max _ 0 _).trans ?_
  rw [dist_zero_left, dist_zero_right]
  exact max_le le_rfl (hd.le.trans hmin)

variable [TLaws] [Divisors]

/-- A Frobenius section of nonnegative degree extends to the plus ring. -/
theorem extend {d : ℕ} {x} (hx : D.turn x = p^d * D.view x) :
    ∃ y, peer p D.I y = x := by
  obtain ⟨z, hz, he⟩ := interpolate d (res p _ (Region.unit_le D.node) x)
  obtain ⟨w, hw⟩ := (D.ray_high (x - peer p D.I z) d).mpr (by rwa [map_sub, res_res])
  have ew : D.turn w = D.view w := by
    apply mul_left_cancel₀ (a := (p : Glass p D.J)^d * ray p D.J ^ d)
    · exact mul_ne_zero ((p_unit ..).pow d).ne_zero (pow_ne_zero _ t_ne_zero)
    conv_rhs =>
      rw [mul_assoc, ← D.view_ray, ← map_pow, ← map_mul, ← hw, map_sub, view_peer]
    rw [← mul_pow, ← D.turn_ray, ← map_pow, ← map_mul, ← hw, map_sub, hx, turn_peer,
      hz, map_mul, map_pow, map_natCast, mul_sub]
  obtain ⟨c, rfl⟩ := D.fixed ew
  refine ⟨ray p _ ^ d * algebraMap _ _ c + z, ?_⟩
  rw [map_add, map_mul, map_pow, peer_ray, AlgHom.commutes, ← hw, sub_add_cancel]

end Scope
end OAI.NumberTheory.Langlands.Near
