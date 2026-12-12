module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RectangleMeasurements


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Rect

open OAI.NumberTheory.Transcendence.Schanuel.CAT Real Filter Topology
open scoped NNReal

variable {M X : Type*} [MetricSpace M] [MetricSpace X]

/-! ## The quadrilateral -/

lemma meet_sq [Space X] (b e p u : X)
    (hr : dist b p ^ 2 = dist b e ^ 2 + dist e p ^ 2) :
    (2 * dist (chord b p halfTime) (chord e u halfTime)) ^ 2 ≤
      dist b u ^ 2 + dist p u ^ 2 - dist e u ^ 2 := by
  have h := cn_joint b e p u halfTime
  rw [coe_halfTime, cross] at h
  linarith

lemma diag_sq [Space X] (b e p u : X)
    (hr : dist b p ^ 2 = dist b e ^ 2 + dist e p ^ 2) :
    dist e u ^ 2 ≤ dist b u ^ 2 + dist p u ^ 2 :=
  sub_nonneg.mp ((sq_nonneg _).trans (meet_sq _ _ _ _ hr))

private lemma diag_lower {a s ε : ℝ} (ha : 0 ≤ a) (he : 0 ≤ ε) (h : √2 * a ≤ s + ε) :
    2 * a ^ 2 - 4 * a * ε ≤ s ^ 2 := by
  have h2 : √2 ≤ 2 := by rw [sqrt_le_iff]; norm_num
  have hr : 0 ≤ √2 := sqrt_nonneg _
  linear_combination 2 * √2 * a * h + sq_nonneg (s - √2 * a)
    + 2 * a * ε * h2 - a ^ 2 * sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

/-- Simple swap inequality with tolerance. -/
lemma swap_bound [Space X] {b e p u : X} {ε : ℝ} (he : 0 ≤ ε)
    (hr : dist b p ^ 2 = dist b e ^ 2 + dist e p ^ 2)
    (hv : dist b u ≤ dist b e + ε) (hw : dist p u ≤ dist e p + ε)
    (hs : √2 * dist b e ≤ dist e u + ε) :
    dist b e ≤ dist e p + 8 * ε := by
  by_contra! lt
  -- a² ≤ L² + 6aε + 2Lε + 2ε², so (a - 3ε)² ≤ L² + 2Lε + 11ε² ≤ (L+5ε)².
  have hi : (dist b e - 3 * ε) ^ 2 ≤ (dist e p + 5 * ε) ^ 2 := by
    have L : 0 ≤ dist e p := dist_nonneg
    linear_combination diag_sq b e p u hr
      + pow_le_pow_left₀ dist_nonneg hv 2 + pow_le_pow_left₀ dist_nonneg hw 2
      + diag_lower dist_nonneg he hs
      + 14 * sq_nonneg ε + 8 * ε * L
  linarith [le_of_sq_le_sq hi (by positivity)]

/-! ## The ray -/

namespace Screen
variable (R : Screen M X) (z y : M)

lemma pt_resolves :
    dist (R.pt z 0) (R.pt y 1) ^ 2 =
    dist (R.pt z 0) (R.pt z 1) ^ 2 + dist (R.pt z 1) (R.pt y 1) ^ 2 := by
  simp [R.sq, add_comm]

lemma dist_same_height (t : ℝ≥0) : dist (R.pt z t) (R.pt y t) = dist z y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, R.sq, sub_self]
  ring

lemma bus (t : ℝ≥0) :
    (R.ray z).bus (R.pt y t) = -(t : ℝ) * R.speed ^ 2 := by
  let r := R.ray z
  refine tendsto_nhds_unique (r.tendsto_sq _) ?_
  have h := r.tendsto_sq (r t)
  rw [r.bus_ray] at h
  have hl : Tendsto (fun s : ℝ≥0 => 2 * (s : ℝ)) atTop atTop :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop (by norm_num)
  convert (h.add (tendsto_const_nhds (x := dist y z ^ 2) |>.div_atTop hl)) using 1
  · funext s
    rw [← add_div]
    change (dist (R.pt y t) (R.pt z s) ^ 2 - _) / _ =
      (dist (R.pt z t) (R.pt z s) ^ 2 - _ + _) / _
    rw [R.sq, R.sq, dist_self]
    ring
  · rw [add_zero]
    rfl

variable [Space X]

lemma advance [CompleteSpace X] (t : ℝ≥0) :
    (R.ray z).flow 1 (R.pt y t) = R.pt y (t+1) := by
  symm
  apply Ray.eq_flow
  · change dist ((R.ray y) t) ((R.ray y) (t+1)) ≤ _ * (R.ray y).speed
    rw [Ray.dist_eq, NNReal.dist_eq]
    simp
  · rw [bus, bus]
    change _ ≤ _ - _ * R.speed ^ 2
    push_cast
    exact (by ring : _ = _).le

lemma halfway [Space M] :
    (R.ray z).bus (chord (R.pt z 0) (R.pt y 1) halfTime) = -(R.speed ^ 2) / 2 := by
  have e : R.pt (chord z y halfTime) (1/2) =
      chord (R.pt z 0) (R.pt y 1) halfTime := by
    apply eq_chord
    · apply le_of_sq_le_sq _ (by rw [coe_halfTime]; positivity)
      rw [R.sq, dist_chord_left, mul_pow (halfTime : ℝ) (dist (R.pt z 0) _), R.sq,
          coe_halfTime]
      push_cast
      exact le_of_eq (by ring)
    · apply le_of_sq_le_sq _ (by rw [coe_halfTime]; exact mul_nonneg (by norm_num) dist_nonneg)
      rw [R.sq, dist_chord_right, mul_pow _ (dist (R.pt z 0) _), R.sq, coe_halfTime]
      push_cast
      exact le_of_eq (by ring)
  rw [← e, bus]
  push_cast
  ring

lemma bus_vertex [Space M] (u : X) :
    -(2 * dist (chord (R.pt z 0) (R.pt y 1) halfTime)
      (chord (R.pt z 1) u halfTime)) * R.speed ≤ (R.ray z).bus u := by
  have h := (R.ray z).bus_sub_le (chord (R.pt z 0) (R.pt y 1) halfTime)
    (chord (R.pt z 1) u halfTime)
  rw [R.halfway] at h
  change _ ≤ R.speed * _ at h
  have g := (R.ray z).bus_chord (R.pt z 1) u halfTime
  rw [coe_halfTime, R.bus, NNReal.coe_one] at g
  linear_combination 2 * h + 2 * g

end Screen

/-! ## From the approximate square to the flow estimate -/

private lemma headroom {a v w s m f ε : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : Near a v w s ε) (hm : (2*m)^2 ≤ v^2 + w^2 - s^2)
    (hf : f^2 ≤ w^2 - a^2 + 2 * a * (2*m)) :
    m ≤ blur a ε / 3 ∧ f ≤ blur a ε / 3 := by
  have he := h.nonneg
  have hw' := pow_le_pow_left₀ hw h.via 2
  have hm2 : (2*m)^2 ≤ 12 * a * ε + 8 * ε^2 := by
    linear_combination hm + pow_le_pow_left₀ hv h.base 2 + hw' + diag_lower ha he h.diagonal
  unfold blur
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  constructor
  · apply le_sqrt_of_sq_le
    linear_combination hm2 / 4 + a * he + 2 * sq_nonneg ε +
      2 * a * sqrt_nonneg (12 * a * ε + 8 * ε^2)
  · apply le_sqrt_of_sq_le
    linear_combination hf + hw' + 2 * a * le_sqrt_of_sq_le hm2

lemma Screen.first [Space M] [Space X] [CompleteSpace X] {R : Screen M X}
    {z y : M} {u : X} {ε : ℝ} (h : R.near z y u ε) :
    dist (chord (R.pt z 0) (R.pt y 1) halfTime)
      (chord (R.pt z 1) u halfTime) ≤ blur R.speed ε / 3 ∧
    dist ((R.ray z).flow 1 u) (R.pt y 1) ≤ blur R.speed ε / 3 := by
  refine headroom R.nonneg dist_nonneg dist_nonneg h
    (meet_sq _ _ _ _ (R.pt_resolves z y)) ?_
  have hi := (R.ray z).evi 1 u (R.pt y 1)
  rw [R.bus, NNReal.coe_one, dist_comm u] at hi
  change _ ≤ _ + (1 * R.speed)^2 at hi
  linear_combination hi + 2 * R.bus_vertex z y u

private lemma path_est {a D H v : ℝ} (hH : 2 ≤ H)
    (hv : v^2 = D^2 + (1-H)^2 * a^2) :
    a + v ≤ √(H^2 * a^2 + H / (H-1) * D^2) := by
  have h : 0 < H-1 := by linarith
  apply le_sqrt_of_sq_le
  field_simp
  -- (H-1)(a+v)^2 ≤ (H-1)*H²*a² + H*D²:
  -- difference = ((H-1)*a-v)^2
  linear_combination H * hv + sq_nonneg ((H-1)*a-v)

/-- The geometric certificate. -/
theorem Screen.view [Space M] [Space X] [CompleteSpace X] {R : Screen M X}
    {z y : M} {u : X} {ε : ℝ} (h : R.near z y u ε) :
    View R z y u (blur R.speed ε / 3) := by
  obtain ⟨hm, hf⟩ := Screen.first h
  have lo (Z : M) (t : ℝ≥0) :
      dist (R.pt y 1) (R.pt Z (t+1)) ≤ dist u (R.pt Z t) + blur R.speed ε / 3 := by
    rw [← R.advance z, add_comm]
    apply (dist_triangle _ _ _).trans (add_le_add _ ((R.ray z).dist_flow_le ..))
    exact (dist_comm ..).trans_le hf
  refine ⟨R.bus z, fun Z => R.advance z Z, R.halfway z y, hm, ?_, hf, lo, ?_⟩
  · have hi := (R.ray z).lipschitz_bus.dist_le_mul ((R.ray z).flow 1 u) (R.pt y 1)
    rw [Real.dist_eq, Ray.bus_flow, R.bus, NNReal.coe_one] at hi
    change _ ≤ R.speed * dist _ _ at hi
    have hs : (R.ray z).speed = R.speed := rfl
    rw [hs, one_mul, neg_one_mul, sub_neg_eq_add, sub_add_cancel] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hf R.nonneg)
  · intro Z H hH
    constructor
    · refine Eq.trans_le ?_ (lo Z H)
      rw [← sqrt_sq (dist_nonneg (x := _) (y := R.pt Z (H+1))), R.sq]
      push_cast
      congr 1; ring
    · apply (dist_triangle u (R.pt y 1) _).trans
      have hu := dist_triangle u ((R.ray z).flow 1 u) (R.pt y 1)
      rw [Ray.dist_flow, NNReal.coe_one, one_mul] at hu
      change _ ≤ R.speed + _ at hu
      have he := R.sq y Z 1 H
      rw [NNReal.coe_one] at he
      linear_combination hu + hf + path_est hH he

/-! ## The two-copy estimate calculus -/

-- Propagate slack through one layer.
private lemma push_slack {a p x y r : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hle : p ≤ 2) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (h : x ≤ y + r) :
    √(a + p * x^2) ≤ √(a + p * y^2) + 2 * r := by
  have hu : 0 ≤ a + p * y^2 := by positivity
  have hl : p * y ≤ 2 * √(a + p * y^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hp' : p ≤ 4 := by linarith
    linear_combination p * y^2 * hp' + 4 * ha - 4 * sq_sqrt hu
  rw [sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  linear_combination p * pow_le_pow_left₀ hx h 2 + 2 * r * hl
    + r^2 * hle + 2 * sq_nonneg r - sq_sqrt hu

lemma Single.combine {a D H J δ t d : ℝ} (hH : 2 ≤ H) (hJ : 2 ≤ J)
    (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (h : Single H a t (δ/3) d)
    (g : Single J a D (δ/3) t) : Focus H J a D δ d := by
  have hr : 0 ≤ δ/3 := by positivity
  have h0 : 0 ≤ H^2 * a^2 := by positivity
  constructor
  · have hp := push_slack h0 (p := 1) (by norm_num) (by norm_num)
        (sqrt_nonneg _) hr g.lower
    rw [sq_sqrt (by positivity), one_mul, one_mul, ← add_assoc, ← add_mul] at hp
    linarith [h.lower]
  · have hpos : 0 ≤ H / (H - 1) := div_nonneg (by linarith) (by linarith)
    have jpos : 0 ≤ J / (J - 1) := div_nonneg (by linarith) (by linarith)
    have hle : H / (H - 1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hp := push_slack h0 hpos hle ht hr (g.upper.trans_eq (add_comm ..))
    rw [sq_sqrt (by positivity)] at hp
    linarith [h.upper]

/-! ## Limit calculations -/

lemma Single.mul {H a D δ d : ℝ} (h : Single H a D δ d) {r : ℝ} (hr : 0 ≤ r) :
    Single H (r * a) (r * D) (r * δ) (r * d) := by
  constructor
  · rw [← mul_add]
    refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left h.lower hr)
    rw [← rsqrt_mul hr]
    congr 1
    ring
  · refine (mul_le_mul_of_nonneg_left h.upper hr).trans_eq ?_
    rw [mul_add, ← rsqrt_mul hr]
    congr 2
    ring

lemma Single.gain {H a D d : ℝ} (h : Single H a D 0 d) (hH : 2 ≤ H) :
    gain H a D d := by
  obtain ⟨hl, hu⟩ := h
  rw [add_zero, sqrt_le_iff] at hl
  have hs : 0 ≤ H / (H - 1) := div_nonneg (by linarith) (by linarith)
  rw [zero_add, le_sqrt hl.1 (by positivity)] at hu
  have hpos : 0 < H - 1 := by linarith
  have he : H / (H - 1) * D^2 = D^2 + D^2 / (H - 1) := by field_simp; ring
  constructor <;> linarith [hl.2]

lemma Focus.recovery {H J a D d : ℝ} (h : Focus H J a D 0 d)
    (hH : 2 ≤ H) (hJ : 2 ≤ J) : recovery H J a D (corrected H J a d) := by
  obtain ⟨hl, hu⟩ := h
  rw [add_zero, sqrt_le_iff] at hl
  have hpos : 0 < H - 1 := by linarith
  have jpos : 0 < J - 1 := by linarith
  have h' : 0 ≤ H := by linarith
  have j' : 0 ≤ J := by linarith
  rw [zero_add, le_sqrt hl.1 (by positivity)] at hu
  dsimp [recovery, corrected]
  constructor
  · linarith [hl.2]
  · refine (sub_le_sub_right (sub_le_sub_right hu _) _).trans_eq ?_
    field_simp
    ring

lemma Single.tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {b L ε f : α → ℝ} {H a D δ d : ℝ}
    (h : ∀ᶠ i in l, Single H (b i) (L i) (ε i) (f i))
    (ha : Tendsto b l (𝓝 a)) (hD : Tendsto L l (𝓝 D)) (he : Tendsto ε l (𝓝 δ))
    (hd : Tendsto f l (𝓝 d)) : Single H a D δ d :=
  ⟨le_of_tendsto_of_tendsto
    (((ha.pow 2).const_mul _).add (hD.pow 2)).sqrt (hd.add he) (h.mono fun _ => lower),
   le_of_tendsto_of_tendsto hd
    (he.add (((ha.pow 2).const_mul _).add ((hD.pow 2).const_mul _)).sqrt)
    (h.mono fun _ => upper)⟩

namespace Zoom
variable {ι : Type*} (Z : Zoom ι)

lemma sees_zero : Z.sees (fun _ => 0) 0 := by simp [sees]

variable {Z} {a b : ι → ℝ} {s t : ℝ}

lemma sees.sub (ha : Z.sees a s) (hb : Z.sees b t) :
    Z.sees (fun i => a i - b i) (s - t) := by
  unfold sees at *
  simpa only [mul_sub] using ha.sub hb

lemma sees.const_mul (ha : Z.sees a s) (c : ℝ) :
    Z.sees (fun i => c * a i) (c * s) := by
  unfold sees at *
  exact (ha.const_mul c).congr fun i => mul_left_comm ..

lemma seesSq.squeeze_zero (hb : Z.seesSq b 0) (h : ∀ᶠ i in Z.l, |a i| ≤ b i) :
    Z.seesSq a 0 := by
  unfold seesSq at *
  refine squeeze_zero_norm' (h.mono fun i hi => ?_) hb
  dsimp
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  gcongr

theorem pass (Z : Zoom ι) : Z.Pass where
  tolerance_zero ha hv hw hs := by
    simpa [tolerance] using
      (Z.sees_zero.max ((ha.const_mul √2).sub hs)).max ((hv.sub ha).max (hw.sub ha))
  vanishes ha he := by
    unfold sees at *
    exact (tendsto_blur_zero ha he).congr fun i => blur_mul (Z.pos i).le ..
  third hd := by simpa using hd.div_const 3
  residual hd h := Z.sees_zero.squeeze hd h
  residualSq ha hd h := seesSq.squeeze_zero (by simpa using ha.mul hd) h
  gain hH ha hD he hd h :=
    (Single.tendsto (h.mono fun i hi => hi.mul (Z.pos i).le) ha hD he hd).gain hH
  recovery hH hJ ha hD he hd h :=
    (Focus.tendsto (h.mono fun i hi => hi.mul (Z.pos i).le) ha hD he hd).recovery hH hJ

end Zoom

lemma recovery.cube_bound {J a D c : ℝ} (hJ : 2 ≤ J)
    (h : recovery (J^3) J a D c) :
    c ≤ D^2 + (a^2 + 2 * D^2) / (J-1) := by
  have hJ0 : 0 ≤ J := by linarith
  have hJ1 : 0 < J-1 := by linarith
  have hle : J * D^2 / (J-1) ≤ J * D^2 :=
    div_le_self (by positivity) (by linarith)
  have hi : (J^2 * a^2 + J * D^2 / (J-1)) / (J^3-1) ≤
      (a^2 + D^2) / (J-1) := by
    rw [show J^3-1 = (J^2+J+1)*(J-1) by ring, ← div_div]
    apply div_le_div_of_nonneg_right _ hJ1.le
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ J^2 * a^2 + J * D^2 := by gcongr
      _ ≤ a^2 * (J^2+J+1) + D^2 * (J^2+J+1) := by
        rw [mul_comm _ (a^2), mul_comm _ (D^2)]
        gcongr <;> linarith [sq_nonneg J]
      _ = _ := by ring
  have hu := h.2.trans (add_le_add le_rfl hi)
  rw [← add_div, show D^2 + (a^2+D^2) = a^2 + 2 * D^2 by ring] at hu
  linarith

universe u

theorem extraction : Extraction.{u} where
  pass := Zoom.pass
  recover hH hJ h := h.recovery hH hJ
  cube {a D c} h := by
    have ht : Tendsto (fun J : ℝ => J-1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    have hc : Tendsto (fun J => D^2 + (a^2 + 2 * D^2) / (J-1)) atTop (𝓝 (D^2)) := by
      simpa using (tendsto_const_nhds (x := D^2)).add
        ((tendsto_const_nhds (x := a^2 + 2 * D^2)).div_atTop ht)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      (h.mono fun _ hi => sub_nonneg.mp hi.1)
      ((h.and (eventually_ge_atTop 2)).mono fun _ hi => hi.1.cube_bound hi.2)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Rect
