module

public import OAI.NumberTheory.Langlands.Concave.MoreauSlope
public import OAI.NumberTheory.Langlands.PairBasic
public import Mathlib.Analysis.Real.Sqrt
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Proximal surplus inequalities

For Paper 9 `sr:19:upper` (use stronger distance polarization
bound, avoiding tangent cones), `sr:19:near`, slope bounds as
`sr:23:slope`. Also characterization of (sharp) reserve by
improvement under pure proximal step.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DegreePair

open _root_.Filter
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X] {D : DegreePair X} {a b A : ℝ}

/-- Positive combination lower bound at arbitrary time. -/
lemma HasError.lower (h : D.HasError A) (ha : 0 < a) (hb : 0 < b)
    {t : ℝ} (ht : 0 < t) (x : X) :
    a * D.h.M (t * a) x + b * D.v.M (t * b) x - A * t * (a + b) ^ 2 ≤ (D.mix a b).M t x := by
  have hh := h (mul_pos ht ha) (mul_pos ht hb) x
  rw [D.surplus_scale ht ha hb] at hh
  apply le_of_mul_le_mul_left _ ht
  linarith

variable [CAT0 X]

lemma upper (D : DegreePair X) (ha : 0 < a) (hb : 0 < b)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : X) :
    (D.mix a b).M ((a / s + b / t)⁻¹) x ≤ a * D.h.M s x + b * D.v.M t x := by
  refine Concave.M_le _ (fun y hy => ?_)
  rw [D.mix_apply ha hb, div_mul_eq_div_div, div_inv_eq_mul]
  linear_combination a * D.h.le_M hs x hy.1 + b * D.v.le_M ht x hy.2

variable [CompleteSpace X]

lemma recover_mix (ha : 0 < a) (hb : 0 < b) {x : X} {r : ℝ}
    (h : ∀ s t : ℝ, 0 < s → 0 < t → r ≤ a * D.h.M s x + b * D.v.M t x) :
    x ∈ D.dom ∧ r ≤ D.mix a b x := by
  have hh t (ht : 0 < t) : x ∈ D.h.dom ∧ (r - b * D.v.M t x) / a ≤ D.h x :=
    D.h.recover fun s hs => (div_le_iff₀' ha).mpr (sub_le_iff_le_add.mpr (h s t hs ht))
  have vv : x ∈ D.v.dom ∧ (r - a * D.h x) / b ≤ D.v x :=
    D.v.recover fun t ht => (div_le_iff₀' hb).mpr
      (sub_le_comm.mp ((div_le_iff₀' ha).mp (hh t ht).2))
  rw [mix_apply _ ha hb]
  exact ⟨⟨(hh 1 zero_lt_one).1, vv.1⟩, sub_le_iff_le_add'.mp ((div_le_iff₀' hb).mp vv.2)⟩

lemma sandwich (ha : 0 < a) (hb : 0 < b) {f : Concave X} (C : ℝ)
    (up : ∀ s t : ℝ, 0 < s → 0 < t → ∀ x,
      f.M ((a / s + b / t)⁻¹) x ≤ a * D.h.M s x + b * D.v.M t x)
    (lo : ∀ t : ℝ, 0 < t → ∀ x, a * D.h.M (t * a) x + b * D.v.M (t * b) x - t * C ≤ f.M t x) :
    f.Same (D.mix a b) := by
  rw [Concave.same_iff_levels]
  intro x r

  constructor
  · rintro ⟨hx, hv⟩
    exact recover_mix ha hb fun s t hs ht =>
      hv.trans ((f.le_M_self (by positivity) hx).trans (up s t hs ht x))
  rintro ⟨hx, hv⟩
  rw [mix_apply _ ha hb] at hv
  have ht : Tendsto (fun t => r - t * C) (𝓝[>] (0:ℝ)) (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).sub
      ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const C)
  refine f.recover_of_tendsto tendsto_id ht tendsto_const_nhds ?_
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  refine le_trans ?_ (lo t ht x)
  gcongr
  refine hv.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (D.h.le_M_self (mul_pos ht ha) hx.1) ha.le
  · exact mul_le_mul_of_nonneg_left (D.v.le_M_self (mul_pos ht hb) hx.2) hb.le

lemma weighted_gap (f : Concave X) (ha : 0 < a) (x : X) {y : X} (hy : y ∈ f.dom) :
    a * (f y - f.M a x) ≤ (dist x y ^ 2 - dist (f.prox a x) y ^ 2) / 2 := by
  have h := f.gap ha x hy
  field_simp at h
  linarith

variable (D)

lemma surplus_le_h (ha : 0 < a) (hb : 0 < b) (x : X) :
    let z := (D.mix a b).prox 1 x
    D.surplus a b x ≤ a * (D.h z - D.h.M a x) - dist (D.v.prox b x) z ^ 2 / 2 := by
  intro z
  rw [surplus, Concave.M_eq _ zero_lt_one, mix_apply _ ha hb]
  linear_combination weighted_gap D.v hb x ((D.mix a b).prox_mem zero_lt_one x).2

lemma surplus_le_v (ha : 0 < a) (hb : 0 < b) (x : X) :
    let z := (D.mix a b).prox 1 x
    D.surplus a b x ≤ b * (D.v z - D.v.M b x) - dist (D.h.prox a x) z ^ 2 / 2 := by
  simpa only [swap_h, swap_v, surplus_swap, (D.mix_swap b a).prox] using D.swap.surplus_le_h hb ha x

lemma surplus_le (ha : 0 < a) (hb : 0 < b) (x : X) :
    let z := (D.mix a b).prox 1 x
    D.surplus a b x ≤
      (dist x z ^ 2 - dist (D.h.prox a x) z ^ 2 - dist (D.v.prox b x) z ^ 2) / 2 := by
  intro z
  linear_combination D.surplus_le_h ha hb x +
    weighted_gap D.h ha x ((D.mix a b).prox_mem zero_lt_one x).1

lemma surplus_cross (ha : 0 < a) (hb : 0 < b) (x : X) :
    let z := (D.mix a b).prox 1 x
    let p := D.h.prox a x
    let q := D.v.prox b x
    D.surplus a b x + (dist q z - dist x p) ^ 2 / 2 ≤
      (dist x p ^ 2 + dist x q ^ 2 - dist p q ^ 2) / 2 := by
  intro z p q
  linear_combination D.surplus_le ha hb x + CAT0.quadrilateral x p q z / 2

lemma surplus_le_polarization (ha : 0 < a) (hb : 0 < b) (x : X) :
    let p := D.h.prox a x
    let q := D.v.prox b x
    D.surplus a b x ≤ (dist x p ^ 2 + dist x q ^ 2 - dist p q ^ 2) / 2 := by
  intro p q
  exact le_trans (le_add_of_nonneg_right (by positivity)) (D.surplus_cross ha hb x)

lemma dist_mix_prox (ha : 0 < a) (hb : 0 < b) (x : X) :
    dist x ((D.mix a b).prox 1 x) ≤
      2 * (dist x (D.h.prox a x) + dist x (D.v.prox b x)) +
        √(max 0 (-(2 * D.surplus a b x))) := by
  let p := D.h.prox a x
  let q := D.v.prox b x
  let z := (D.mix a b).prox 1 x
  let e := max 0 (-(2 * D.surplus a b x))

  have he : -(2 * D.surplus a b x) ≤ (√e) ^ 2 := by
    rw [Real.sq_sqrt (le_max_left ..)]
    exact le_max_right ..
  have h : dist q z - dist x p ≤ dist x p + dist x q + √e := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h0 : 0 ≤ 2 * dist x p * dist x q + 2 * (dist x p + dist x q) * √e := by positivity
    linear_combination 2 * D.surplus_cross ha hb x + he +
      sq_nonneg (dist p q) + h0
  linarith [dist_triangle x q z]

variable {D} {χ : ℝ} {x : X}

lemma HasReserve.h_gain_mix (h : D.HasReserve χ) (ha : 0 < a) (hb : 0 < b) (x : X) :
    D.h.M a x + b * χ ≤ D.h ((D.mix a b).prox 1 x) := by
  apply le_of_mul_le_mul_left _ ha
  linear_combination h ha hb x + D.surplus_le_h ha hb x +
    sq_nonneg (dist (D.v.prox b x) ((D.mix a b).prox 1 x)) / 2

lemma HasReserve.tendsto_prox_v (h : D.HasReserve χ) (hx : x ∈ D.h.dom) (hb : 0 < b) :
    Tendsto (fun a : ℝ => (D.mix a b).prox 1 x) (𝓝[>] 0) (𝓝 (D.v.prox b x)) := by
  let q := D.v.prox b x
  let p a := D.h.prox a x
  let e a := dist x (p a) ^ 2 + dist x q ^ 2 - dist (p a) q ^ 2 - 2 * (a * b * χ)
  have hp : Tendsto p (𝓝[>] 0) (𝓝 x) := D.h.tendsto_prox_zero hx
  have hp' := (tendsto_const_nhds (x := x)).dist hp
  rw [dist_self] at hp'
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((((hp'.pow 2).add_const (dist x q ^ 2)).sub
      ((hp.dist (tendsto_const_nhds (x := q))).pow 2)).sub
      (((ha.mul_const b).mul_const χ).const_mul 2))
    exact h0.trans_eq (by congr 1; ring)

  have ht := hp'.add he.sqrt
  rw [Real.sqrt_zero, zero_add] at ht
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht)
  filter_upwards [eventually_mem_nhdsWithin] with a (ha : 0 < a)
  rw [dist_comm, ← sub_le_iff_le_add']
  refine Real.le_sqrt_of_sq_le ?_
  unfold e p q
  linear_combination 2 * D.surplus_cross ha hb x + 2 * h ha hb x

/-- Every vertical proximal step improves horizontal degree. -/
lemma HasReserve.h_gain (h : D.HasReserve χ) (hb : 0 < b) (hx : x ∈ D.h.dom) :
    D.v.prox b x ∈ D.h.dom ∧ D.h x + b * χ ≤ D.h (D.v.prox b x) := by
  refine (D.h.isClosed _).mem_of_tendsto (h.tendsto_prox_v hx hb) ?_
  filter_upwards [eventually_mem_nhdsWithin] with a (ha : 0 < a)
  exact ⟨((D.mix a b).prox_mem zero_lt_one x).1,
    (add_le_add_left (D.h.le_M_self ha hx) _).trans (h.h_gain_mix ha hb x)⟩

lemma HasReserve.v_gain (h : D.HasReserve χ) (ha : 0 < a) (hx : x ∈ D.v.dom) :
    D.h.prox a x ∈ D.v.dom ∧ D.v x + a * χ ≤ D.v (D.h.prox a x) :=
  h.swap.h_gain ha hx

lemma weighted_M (f : Concave X) (ha : 0 < a) (x : X) :
    a * f.M a x = a * f (f.prox a x) - dist x (f.prox a x) ^ 2 / 2 := by
  rw [f.M_eq ha]
  field_simp

/-- Defect in the sequential steps. -/
lemma sequential_le (D : DegreePair X) (ha : 0 < a) (hb : 0 < b) (x : X) :
    let p := D.h.prox a x
    let z := D.v.prox b p
    z ∈ D.h.dom →
    a * (D.h z - D.h p) + dist ((D.mix a b).prox 1 x) z ^ 2 / 2 ≤ D.surplus a b x := by
  intro p z hz
  let q := D.v.prox b x
  have hm := (D.mix a b).gap zero_lt_one x (y := z) ⟨hz, D.v.prox_mem hb p⟩
  rw [mix_apply _ ha hb] at hm
  rw [surplus, weighted_M _ ha, weighted_M _ hb]
  have hq := CAT0.squared_diagonals x p z q
  rw [dist_comm q x] at hq
  linear_combination hm + D.v.gap' hb p (D.v.prox_mem hb x) / 2 + hq / 2

lemma reserve_iff_gain : D.HasReserve χ ↔
    ∀ ⦃b : ℝ⦄, 0 < b → ∀ ⦃x⦄, x ∈ D.h.dom →
      D.v.prox b x ∈ D.h.dom ∧ D.h x + b * χ ≤ D.h (D.v.prox b x) := by
  refine ⟨fun h _ hb _ hx => h.h_gain hb hx, ?_⟩
  intro h a b ha hb x
  obtain ⟨hz, hg⟩ := h hb (D.h.prox_mem ha x)
  refine le_trans ?_ (D.sequential_le ha hb x hz)

  refine le_add_of_le_of_nonneg ?_ (by positivity)
  linear_combination a * hg

variable {c r s : ℝ}

private lemma speed_sq (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 < t)
    (hl : t ^ 2 * c ≤ D.surplus (t * a) (t * b) x) (hs : (D.mix a b).SlopeLe x s) :
    (a * (dist x (D.h.prox (t * a) x) / (t * a))) ^ 2 +
    (b * (dist x (D.v.prox (t * b) x) / (t * b))) ^ 2 ≤ s ^ 2 - 2 * c := by
  rw [surplus_scale _ ht ha hb] at hl
  have hh := D.h.M_rise (mul_pos ht ha) hs.mem.1
  have hv := D.v.M_rise (mul_pos ht hb) hs.mem.2
  have hm := hs.M_le ht
  rw [mix_apply _ ha hb] at hm
  field_simp at hh hv ⊢
  linarith [mul_le_mul_of_nonneg_left hm ht.le]

private lemma slopeLe_of_scaled {f : Concave X} (ha : 0 < a)
    (h : ∀ t : ℝ, 0 < t → (a * (dist x (f.prox (t * a) x) / (t * a))) ^ 2 ≤ c) :
    f.SlopeLe x (√c / a) := by
  refine Concave.slopeLe_iff.mpr (fun t ht => (le_div_iff₀' ha).mpr (Real.le_sqrt_of_sq_le ?_))
  simpa only [div_mul_cancel₀ _ ha.ne'] using h _ (div_pos ht ha)

/-- Separate slope bounds from mixed slope and surplus. -/
lemma slopeLe_of_mix (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ t : ℝ, 0 < t → t ^ 2 * c ≤ D.surplus (t * a) (t * b) x)
    (hs : (D.mix a b).SlopeLe x s) :
    D.h.SlopeLe x (√(s ^ 2 - 2 * c) / a) ∧ D.v.SlopeLe x (√(s ^ 2 - 2 * c) / b) :=
  ⟨slopeLe_of_scaled ha (fun t ht =>
      le_trans (le_add_of_nonneg_right (sq_nonneg _)) (speed_sq ha hb ht (hl t ht) hs)),
    slopeLe_of_scaled hb (fun t ht =>
      le_trans (le_add_of_nonneg_left (sq_nonneg _)) (speed_sq ha hb ht (hl t ht) hs))⟩

private lemma tendsto_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t * a) (𝓝[>] 0) (𝓝[>] 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.mul_const a,
    eventually_mem_nhdsWithin.mono fun _ ht => mul_pos ht ha⟩

/-- Sharp sum-of-squares bound. -/
lemma ascSlope_sq (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ t : ℝ, 0 < t → t ^ 2 * c ≤ D.surplus (t * a) (t * b) x)
    (hs : (D.mix a b).SlopeLe x s) :
    (a * D.h.ascSlope x) ^ 2 + (b * D.v.ascSlope x) ^ 2 ≤ s ^ 2 - 2 * c := by
  obtain ⟨hh, hv⟩ := slopeLe_of_mix ha hb hl hs

  have ht := ((hh.regular.tendsto_speed.comp (tendsto_mul ha)).const_mul a).pow 2
  have hu := ((hv.regular.tendsto_speed.comp (tendsto_mul hb)).const_mul b).pow 2
  refine le_of_tendsto (ht.add hu) ?_
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  exact speed_sq ha hb ht (hl t ht) hs

omit [CAT0 X] [CompleteSpace X] in
lemma HasError.ray (h : D.HasError A) (ha : 0 < a) (hb : 0 < b) (t : ℝ) (ht : 0 < t) :
    t ^ 2 * (-(A * (a + b) ^ 2)) ≤ D.surplus (t * a) (t * b) x := by
  convert h (mul_pos ht ha) (mul_pos ht hb) x using 1
  ring

omit [CAT0 X] [CompleteSpace X] in
lemma HasReserve.ray (h : D.HasReserve χ) (ha : 0 < a) (hb : 0 < b) (t : ℝ) (ht : 0 < t) :
    t ^ 2 * (a * b * χ) ≤ D.surplus (t * a) (t * b) x := by
  convert h (mul_pos ht ha) (mul_pos ht hb) x using 1
  ring

lemma HasError.slopeLe (h : D.HasError A) (ha : 0 < a) (hb : 0 < b)
    (hs : (D.mix a b).SlopeLe x s) :
    D.h.SlopeLe x (√(s ^ 2 + 2 * (A * (a + b) ^ 2)) / a) ∧
      D.v.SlopeLe x (√(s ^ 2 + 2 * (A * (a + b) ^ 2)) / b) := by
  simpa only [mul_neg, sub_neg_eq_add] using slopeLe_of_mix ha hb (h.ray ha hb) hs

omit [CAT0 X] [CompleteSpace X] in
lemma mix_slopeLe (ha : 0 < a) (hb : 0 < b) (hh : D.h.SlopeLe x r) (hv : D.v.SlopeLe x s) :
    (D.mix a b).SlopeLe x (a * r + b * s) where
  mem := ⟨hh.mem, hv.mem⟩
  nonneg := add_nonneg (mul_nonneg ha.le hh.nonneg) (mul_nonneg hb.le hv.nonneg)
  le := by
    intro y hy
    rw [mix_apply _ ha hb, mix_apply _ ha hb]
    linear_combination a * hh.le hy.1 + b * hv.le hy.2

lemma HasError.regular_iff (h : D.HasError A) (ha : 0 < a) (hb : 0 < b) :
    (D.mix a b).Regular x ↔ D.h.Regular x ∧ D.v.Regular x := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨hh, hv⟩ := h.slopeLe ha hb hs
    exact ⟨hh.regular, hv.regular⟩
  · rintro ⟨⟨r, hh⟩, s, hv⟩
    exact (mix_slopeLe ha hb hh hv).regular

lemma HasError.h_le_mix_prox (h : D.HasError A) (ha : 0 < a) (hb : 0 < b)
    (x : X) {t : ℝ} (ht : 0 < t) :
    D.h.M (t * a) x - t * (A * (a + b) ^ 2 / a) ≤ D.h ((D.mix a b).prox t x) := by
  have h1 := D.surplus_le_h (mul_pos ht ha) (mul_pos ht hb) x
  dsimp only at h1
  rw [prox_mix_scale _ ht ha hb] at h1
  apply le_of_mul_le_mul_left _ (mul_pos ht ha)
  rw [mul_sub, show t * a * (t * (A * (a + b) ^ 2 / a)) = t ^ 2 * (A * (a + b) ^ 2) by field_simp]
  linear_combination (h.ray (x := x) ha hb t ht) + h1 +
    sq_nonneg (dist (D.v.prox (t * b) x) ((D.mix a b).prox t x)) / 2

end OAI.NumberTheory.Langlands.DegreePair

namespace OAI.NumberTheory.Langlands

open _root_.Filter
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X] [CAT0 X] [CompleteSpace X]
  {x : X} {a b A : ℝ}

lemma Concave.tendsto_prox_zero_of_closure (f : Concave X) (hx : x ∈ closure f.dom) :
    Tendsto (fun t : ℝ => f.prox t x) (𝓝[>] 0) (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (f.tendsto_prox_zero hy) (ε/3) (by positivity),
    eventually_mem_nhdsWithin] with t hd (ht : 0 < t)
  linarith [dist_triangle4 (f.prox t x) (f.prox t y) y x, f.dist_prox ht x y, dist_comm x y]

lemma DegreePair.HasError.tendsto_h {D : DegreePair X}
    (h : D.HasError A) (ha : 0 < a) (hb : 0 < b)
    (hcore : x ∈ closure D.dom) (hx : x ∈ D.h.dom) :
    Tendsto (fun t : ℝ => D.h ((D.mix a b).prox t x)) (𝓝[>] 0) (𝓝 (D.h x)) := by
  rw [tendsto_order]
  constructor
  · intro r hr
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have ht' := (tendsto_const_nhds (x := D.h x)).sub (ht.mul_const (A * (a + b) ^ 2 / a))
    rw [zero_mul, sub_zero] at ht'
    filter_upwards [ht'.eventually (lt_mem_nhds hr), eventually_mem_nhdsWithin]
      with t hi (ht : 0 < t)
    exact hi.trans_le ((sub_le_sub_right (D.h.le_M_self (mul_pos ht ha) hx) _).trans
      (h.h_le_mix_prox ha hb x ht))
  · intro r hr
    have hp := (D.mix a b).tendsto_prox_zero_of_closure hcore
    filter_upwards [hp.eventually ((D.h.isClosed r).isOpen_compl.mem_nhds
      (show _ from fun h => hr.not_ge h.2)), eventually_mem_nhdsWithin] with t hi (ht : 0 < t)
    exact lt_of_not_ge (fun h => hi ⟨((D.mix a b).prox_mem ht x).1, h⟩)

lemma DegreePair.HasError.tendsto_v {D : DegreePair X}
    (h : D.HasError A) (ha : 0 < a) (hb : 0 < b)
    (hcore : x ∈ closure D.dom) (hx : x ∈ D.v.dom) :
    Tendsto (fun t : ℝ => D.v ((D.mix a b).prox t x)) (𝓝[>] 0) (𝓝 (D.v x)) := by
  simpa only [D.swap_h, (D.mix_swap b a).prox] using
    h.swap.tendsto_h hb ha (by rw [D.swap_dom]; exact hcore) hx

end OAI.NumberTheory.Langlands
