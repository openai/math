module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeeds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.PenalizedMinimum
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SweepEstimates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Oscillation estimate for a smooth sweep

Measurement estimate in our proof of *Arithmetic estimates* G.4.
The main proof uses `crevice`; also retained is the estimate
for the alternative short-screen method (`Wing.proxy`).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Vec OAI.NumberTheory.Transcendence.Schanuel.CAT Filter MeasureTheory
open scoped Kinetic Topology

variable [Digit]
section

variable {A : Arena} {t : Therm}

local notation "X" => ComplexState A t Unit

/-- Edge with one reverse estimate. -/
public structure Feather (P : PairGauge) (a b : X) (η : ℝ) : Prop where
  edge : Edge a b
  through : P.X a b + P.Y a b ≤ η
  reverse : P.X b a ≤ η ∨ P.Y b a ≤ η

/-- Q(s) in the proof sketch = `Q a b (w.dial s)`. -/
@[expose] public def Q (a b x : X) := dist x a ^ 2 - dist x b ^ 2

variable [A.FlagInterpolation] [A.Fold] [Kinetic]

@[expose] public def nodeStage : Stage X where
  D := {x | x.Maxwell}
  complete := StateSpace.isClosed_Maxwell.isComplete
  convex := StateSpace.geoconvex_Maxwell
  g := StateSpace.dial
  iso := StateSpace.isometry_dial
  zero := StateSpace.dial_zero
  add := StateSpace.dial_add
  invariant s _ hx := StateSpace.Maxwell.dial hx s
  cont x := by
    have hx : Continuous fun s : ℝ => (s, x) := continuous_id.prodMk continuous_const
    have h := StateSpace.continuous_dial.comp hx
    exact h

variable {P : PairGauge} {a b w z x y : ComplexState A t Unit} {d η p σ c R : ℝ}

/-- Smooth test node inherits speed bound. -/
public lemma smooth_dialBound (hw : nodeStage.Smooth d p a w)
    (ha : DilationSpeedBound a p) : DilationSpeedBound w p :=
  ⟨ha.1, fun s => by
    rw [dist_comm]
    exact (hw.displ s).trans (by rw [dist_comm]; exact ha.2 s)⟩

private lemma finite_speed (h : Edge x y) : speed x ≠ ⊤ := by
  obtain ⟨_, hu⟩ := h.2.2
  exact Speed.atA.bound_ne_top (Speed.atA.pair_dial hu)

private lemma tends (h : Edge x y) :
    Tendsto (fun s => dist x (x.dial s) / s) (𝓝[>] 0) (𝓝 (speed x).toReal) := by
  apply ((ENNReal.tendsto_toReal (finite_speed h)).comp
    ((Speed.atA.speed_limit x).mono_left (nhdsGT_le_nhdsNE _))).congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [Function.comp_apply, dist_comm, abs_of_pos hs, ENNReal.toReal_ofReal (by positivity)]

variable [A.Spry]

/-! ## Support and meter estimates -/

private structure Supported (z : X) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  edge : Edge z z
  lower {y : X} : Edge y y →
    (speed z).toReal ^ 2 ≤ (speed y).toReal ^ 2 + c * dist z y

private lemma supported (hw : nodeStage.Smooth d p a w)
    (ha : DilationSpeedBound a p) (hd : 0 < d) (s : ℝ) : Supported (w.dial s) (2 * d * p) := by
  have := ha.1
  have hz : Edge (w.dial s) (w.dial s) :=
    Laws.domains.edge.dial (diag_edge hw.mem (smooth_dialBound hw ha)) s
  exact ⟨by positivity, hz, fun hy => hw.support s hy.1 (tends hz) (tends hy)⟩

public lemma X_nonneg (hP : Matches P) (h : Edge a b) : 0 ≤ P.X a b :=
  (Meter.atA hP).psd h 1 0

public lemma Y_nonneg (hP : Matches P) (h : Edge a b) : 0 ≤ P.Y a b :=
  (Meter.atA hP).psd h 0 1

private lemma diag (hP : Matches P) (h : Edge x x) (α γ : ℝ) :
    P.M x x α γ = (α + γ)^2 * (speed x).toReal^2 / 2 :=
  (Diamonds.atA hP).diagonal h.1 (finite_speed h) α γ

private lemma box (hP : Matches P) (h : Feather P a b η)
    (α γ : ℝ) (ha : α ∈ Set.Icc 0 2) (hg : γ ∈ Set.Icc (-2) 0) :
    P.M a b α γ ≤ 8 * η := by
  have d1 : 0 ≤ α := ha.1
  have d2 : 0 ≤ -γ := neg_nonneg.mpr hg.2
  have d3 : -γ ≤ 2 := neg_le.mp hg.1
  have d4 := mul_le_mul ha.2 d3 d2 (by norm_num)
  have cx : α^2 - α * γ ≤ 8 := by
    linear_combination pow_le_pow_left₀ d1 ha.2 2 + d4
  have cy : γ^2 - α * γ ≤ 8 := by
    linear_combination pow_le_pow_left₀ d2 d3 2 + d4
  rw [(Meter.atA hP).quadratic h.edge]
  have h0 := (Meter.atA hP).nonneg (Meter.formulas.arc_of h.edge)
  linear_combination
    mul_le_mul_of_nonneg_right cx (X_nonneg hP h.edge) +
    mul_le_mul_of_nonneg_right cy (Y_nonneg hP h.edge) +
    α * (-γ) * h0 + 8 * h.through

private lemma advance (hP : Matches P) (h : Edge a b) (hz : Edge z z)
    (r : unitInterval) (α γ L : ℝ) (hL : P.M a b α γ ≤ L) :
    P.M (chord z a r) (chord z b r) α γ ≤ P.M z z α γ + r * L := by
  have h0 := r.property.1
  linear_combination (Laws.atA hP).convex_M hz h r α γ +
    (r : ℝ) * ((Meter.atA hP).psd hz α γ + hL)

/-- Cross and use support. -/
private lemma cross_back (hP : Matches P) (hxy : Edge x y)
    (hz : Supported z c) (hx : dist x z ≤ R) (hy : dist y z ≤ R)
    (α γ : ℝ) (e : α + γ = 1) :
    (speed z).toReal ^ 2 ≤ P.M x y α γ + P.M y x α γ + c * R := by
  have rev := Laws.domains.edge.rev hxy
  have edge := Laws.domains.edge.convex hxy rev halfTime
  have convex := (Laws.atA hP).convex_M hxy rev halfTime α γ
  rw [chord_halfTime_symm y x] at edge convex
  rw [diag hP edge, e, show (halfTime : ℝ) = 1/2 from rfl] at convex
  have bound := dist_chord_le x y z z halfTime
  rw [chord_same, dist_comm, show (halfTime : ℝ) = 1/2 from rfl] at bound
  have := hz.nonneg
  linear_combination 2 * convex + c * (bound + hx/2 + hy/2) + hz.lower edge

private lemma behind (hP : Matches P) (h : Edge a b) (hz : Supported z c)
    (ha : dist z a ≤ R) (hb : dist z b ≤ R) (r : unitInterval)
    (α γ : ℝ) (e : α + γ = 1) (rev : P.M b a α γ ≤ η) :
    (speed z).toReal ^ 2 / 2 ≤ P.M (chord z a r) (chord z b r) α γ + r * (η + c * R) := by
  have edge := Laws.domains.edge.convex hz.edge h r
  have f (v : X) (hv : dist z v ≤ R) : dist (chord z v r) z ≤ r * R := by
    rw [dist_chord_left]
    exact mul_le_mul_of_nonneg_left hv r.property.1
  have hd := advance hP (Laws.domains.edge.rev h) hz.edge r α γ η rev
  rw [diag hP hz.edge, e] at hd
  linear_combination hd + cross_back hP edge hz (f a ha) (f b hb) α γ e

/-- The two possible tests. -/
private lemma tests (hP : Matches P) (h : Edge x y) (hσ : |σ| ≤ 1) :
    σ * (P.X x y - P.Y x y) + σ^2 * P.X x y ≤ P.M x y (1+σ) (-1) ∧
    σ * (P.X x y - P.Y x y) + σ^2 * P.Y x y ≤ P.M x y 1 (-1+σ) := by
  have v := (Meter.atA hP).psd h 1 (-1)
  rw [(Meter.atA hP).quadratic h] at v
  have h1 : 0 ≤ 1 + σ := by linarith only [abs_le.mp hσ]
  have h2 : 0 ≤ 1 - σ := by linarith only [abs_le.mp hσ]
  constructor <;> rw [(Meter.atA hP).quadratic h]
  · linear_combination (1 + σ) * v
  · linear_combination (1 - σ) * v

private lemma mixed (hP : Matches P) (h : Feather P a b η) (hz : Supported z c)
    (ha : dist z a ≤ R) (hb : dist z b ≤ R) (hσ : |σ| ≤ 1) (r : unitInterval) :
    σ * (P.X (chord z a r) (chord z b r) - P.Y (chord z a r) (chord z b r)) ≤
      r * (8 * η + σ^2 * (η + c * R)) := by
  have high (α γ : ℝ) (hα : α ∈ Set.Icc 0 2) (hγ : γ ∈ Set.Icc (-2) 0) :=
    advance hP h.edge hz.edge r α γ _ (box hP h α γ hα hγ)
  simp only [diag hP hz.edge] at high
  obtain ⟨x, y⟩ := tests hP (Laws.domains.edge.convex hz.edge h.edge r) hσ
  rcases h.reverse with v | v
  · have lo := behind hP h.edge hz ha hb r 1 0 (by norm_num) v
    have hi := high (1+σ) (-1) (by constructor <;> linarith only [abs_le.mp hσ]) (by norm_num)
    unfold PairGauge.X at x ⊢
    linear_combination x + hi + σ^2 * lo
  · have lo := behind hP h.edge hz ha hb r 0 1 (by norm_num) v
    have hi := high 1 (-1+σ) (by norm_num) (by constructor <;> linarith only [abs_le.mp hσ])
    unfold PairGauge.Y at y ⊢
    linear_combination y + hi + σ^2 * lo

/-! ## First variation and integration -/

variable [FirstVariation]

private lemma spread (hP : Matches P) (h : Feather P a b η)
    {s : ℝ} (hz : Supported (w.dial s) c)
    (ha : dist (w.dial s) a ≤ R) (hb : dist (w.dial s) b ≤ R) (hσ : |σ| ≤ 1)
    {da db : ℝ} (h1 : HasDerivAt (fun r => dist (w.dial r) a ^ 2) da s)
    (h2 : HasDerivAt (fun r => dist (w.dial r) b ^ 2) db s) :
    σ * (-(da - db)) ≤ 8 * η + σ^2 * (η + c * R) := by
  have hd := ((FirstVariation.atA hP).variation s h.edge hz.edge da db h1 h2).2
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left] at hd
  apply le_of_tendsto (hd.const_mul σ)
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with r hr
  lift r to unitInterval using ⟨hr.1.le, hr.2⟩
  have hz0 (x : X) : walk (w.dial s) x 0 = w.dial s := by
    simpa using (FirstVariation.atA hP).walk_def (w.dial s) x 0
  simp only [slope_def_field, sub_zero, hz0, (Diamonds.atA hP).diagonal_xy hz.edge, sub_self,
    (FirstVariation.atA hP).walk_def, ← mul_div_assoc]
  exact (div_le_iff₀' hr.1).mpr (mixed hP h hz ha hb hσ r)

/-- Calibrated pointwise sweep estimate.
Unlike the alternative short screen below, this uses
a stronger support, so the parameter `σ` needn't be small. -/
public lemma MeshScale.Calibrated.crevice
    (hP : Matches P) (h : Feather P a b η)
    {k C D : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    {map : MeshScale.StripMap A t} {f : X} (hw : MeshScale.Calibrated R k C map f w)
    (hR : ∀ s ∈ Set.Icc 0 k, dist (w.dial s) a ≤ D * Real.sqrt k ∧ dist (w.dial s) b ≤ D * Real.sqrt k) :
    2 * |cross (w.dial 0) (w.dial k) b a| ≤ 9 * (k * η) + C * D := by
  have support (s : ℝ) : Supported (w.dial s) (C / Real.sqrt k / k) := by
    have e : Edge (w.dial s) (w.dial s) := ⟨hw.tracks.node _, hw.tracks.node _, hw.tracks.lip _⟩
    refine ⟨by positivity, e, ?_⟩
    intro y hy
    let d := dist (w.dial s) y
    have : 0 ≤ d := dist_nonneg
    have hsup := hw.support s y (d / Real.sqrt k) one_pos (by
      rw [mul_one, div_mul_cancel₀ _ (by positivity), dist_comm])
    have eq : C * (d / Real.sqrt k) * 1 / k = C / Real.sqrt k / k * d := by ring
    rw [eq] at hsup
    have ht : speed y ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (finite_speed hy)
    simpa only [ENNReal.toReal_add ht ENNReal.ofReal_ne_top, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (mul_nonneg (by positivity : 0 ≤ C / Real.sqrt k / k) this)]
      using ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht, ENNReal.ofReal_ne_top⟩) hsup
  have eq : (8 * η + η + C / Real.sqrt k / k * (D * Real.sqrt k)) * |k-0| =
      9 * (k * η) + C * D := by
    rw [sub_zero, abs_of_pos hk]
    field_simp
    ring
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul,
    ← hw.tracks.exact, ← eq, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [hw.tracks.derivatives a b] with s hs hs'
  obtain ⟨ha,hb⟩ := hR s (by simpa only [Set.uIcc_of_le hk.le] using Set.uIoc_subset_uIcc hs')
  obtain ⟨_,_,h1,h2,f⟩ := hs
  rw [f, Real.norm_eq_abs, abs_le]
  constructor
  · linear_combination spread hP h (support s) ha hb (σ := -1) (by simp) h1 h2
  · linear_combination spread hP h (support s) ha hb (σ := 1) (by simp) h1 h2

/-- Pointwise sweep estimate. One reverse bound is enough; the contribution
from the smooth support appears multiplied by a small parameter. -/
public lemma osc (hP : Matches P) (h : Feather P a b η)
    (ha : DilationSpeedBound a p) (hd : 0 < d) (hw : nodeStage.Smooth d p a w)
    (hσ : |σ| ≤ 1) {u v : ℝ}
    (hR : ∀ s ∈ Set.uIcc u v, dist (w.dial s) a ≤ R ∧ dist (w.dial s) b ≤ R) :
    |σ * (Q a b (w.dial v) - Q a b (w.dial u))| ≤
      (8 * η + σ^2 * (η + 2 * d * p * R)) * |v-u| := by
  have lip : LipschitzWith ⟨p, ha.1⟩ (fun s => w.dial s) := by
    exact LipschitzWith.of_dist_le_mul (MoreSpeed.atA.dial_dist (smooth_dialBound hw ha))
  let f (x : X) (s : ℝ) := dist (w.dial s) x ^ 2
  have ac (x : X) : AbsolutelyContinuousOnInterval (f x) u v := by
    have hl := (LipschitzWith.dist_left x).comp lip
    have ac0 : AbsolutelyContinuousOnInterval (fun s => dist (w.dial s) x) u v :=
      hl.lipschitzOnWith.absolutelyContinuousOnInterval
    simp only [f, pow_two]
    exact ac0.mul ac0
  change |σ * ((f a - f b) v - (f a - f b) u)| ≤ _
  rw [← ((ac a).sub (ac b)).integral_deriv_eq_sub, ← intervalIntegral.integral_const_mul,
    ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [(ac a).ae_differentiableAt, (ac b).ae_differentiableAt] with s h1 h2 hsu
  have hs := Set.uIoc_subset_uIcc hsu
  have d1 := (h1 hs).hasDerivAt
  have d2 := (h2 hs).hasDerivAt
  rw [Real.norm_eq_abs, (d1.sub d2).deriv]
  have both := fun τ hτ => spread hP h (supported hw ha hd s)
    (hR s hs).1 (hR s hs).2 (σ := τ) hτ d1 d2
  rw [abs_le]
  constructor
  · exact neg_le.mpr (by rw [← mul_neg]; exact both _ hσ)
  · simpa only [neg_mul_neg, neg_sq] using both (-σ) (by rwa [abs_neg])

/-! ## Screen and proxy at scale k

Here d = 2 log(k)/k is sufficient (less than in our initial sketch):
distance from the smooth test node to the localized proxy becomes
`O(1/√k)`, for an `O(1)` error in Q.
-/

variable {F k C D : ℝ}

omit [A.Spry] [FirstVariation] in
private lemma proxy_error (hk : 0 < k) (hF : 0 ≤ F)
    (hD : dist a b ≤ D * Real.sqrt k) (hy : dist w y ≤ F / Real.sqrt k) (s : ℝ) :
    |Q a b (y.dial s) - Q a b (w.dial s)| ≤ 2 * F * D := by
  rw [show Q a b (y.dial s) - Q a b (w.dial s) = 2 * cross (w.dial s) (y.dial s) a b by
        rw [Q,Q,cross]; ring,
      abs_mul, abs_of_pos (show 0 < (2 : ℝ) by norm_num), mul_assoc]
  gcongr
  refine (abs_cross_le ..).trans ?_
  rw [(StateSpace.isometry_dial s).dist_eq]
  refine (mul_le_mul hy hD dist_nonneg (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

private def reach (F D C : ℝ) := D + F * (C + 1)

/-- Budget for normalized variation times σ;
`z` is normalized η. -/
private def budget (F D C σ z : ℝ) :=
  (8 * z + σ^2 * (z + 4 * F * reach F D C)) * (2*C)

@[expose] public def delta (a b z : X) (k C : ℝ) :=
  (Q a b (z.dial (C*k)) - Q a b (z.dial (-(C*k)))) / Real.log k

private def Reads (a b y : X) (k F D η : ℝ) : Prop :=
  ∀ (C : ℝ), 0 ≤ C → ∀ (σ : ℝ), |σ| ≤ 1 →
    |σ * delta a b y k C| ≤
      budget F D C σ (k / Real.log k * η) + 4 * F * D / Real.log k

omit [Digit] [Kinetic] [FirstVariation] in
private lemma radius (hk : 0 < k) (hr : 1 ≤ Real.log k) (hF : 0 ≤ F) :
    2 * (F / Real.sqrt k / (2 * Real.log k / k)) ≤ F * Real.sqrt k := by
  have : 0 < Real.log k := by linarith
  field_simp
  rw [Real.sq_sqrt hk.le]
  exact le_mul_of_one_le_right (by positivity) hr

private lemma budget_w (hP : Matches P) (hk : 0 < k) (hr : 1 ≤ Real.log k) (hF : 0 ≤ F)
    (h : Feather P a b η) (ha : DilationSpeedBound a (F / Real.sqrt k))
    (hD : dist a b ≤ D * Real.sqrt k)
    (hw : nodeStage.Smooth (2 * Real.log k / k) (F / Real.sqrt k) a w)
    (hC : 0 ≤ C) (hσ : |σ| ≤ 1) :
    |σ * delta a b w k C| ≤ budget F D C σ (k / Real.log k * η) := by
  have qr : 0 < Real.log k := by linarith
  rw [delta, ← mul_div_assoc, abs_div, abs_of_pos qr, div_le_iff₀ qr]
  have hR (s : ℝ) (hs : s ∈ Set.uIcc (-(C*k)) (C*k)) :
      dist (w.dial s) a ≤ reach F D C * Real.sqrt k ∧
      dist (w.dial s) b ≤ reach F D C * Real.sqrt k := by
    rw [Set.uIcc_of_le (neg_le_self (by positivity))] at hs
    have travel : dist (w.dial s) w ≤ F * C * Real.sqrt k := by
      refine ((smooth_dialBound hw ha).2 s).trans
        ((mul_le_mul_of_nonneg_left (abs_le.mpr hs) ha.1).trans ?_)
      field_simp
      rw [Real.sq_sqrt hk.le, mul_right_comm F C k]
    have first : dist (w.dial s) a ≤ F * (C+1) * Real.sqrt k := by
      apply (dist_triangle _ w _).trans
      rw [dist_comm w]
      linarith only [travel, hw.near, radius hk hr hF, dist_nonneg (x := a) (y := w)]
    rw [reach, add_mul, add_comm]
    exact ⟨first.trans (le_add_of_nonneg_right (dist_nonneg.trans hD)),
           (dist_triangle ..).trans (add_le_add first hD)⟩
  refine (osc hP h ha (by positivity) hw hσ hR).trans ?_
  rw [budget, sub_neg_eq_add, abs_of_nonneg (by positivity)]
  apply le_of_eq
  field_simp
  ring

private lemma reads_y (hP : Matches P) (hk : 0 < k) (hr : 1 ≤ Real.log k) (hF : 0 ≤ F)
    (h : Feather P a b η) (ha : DilationSpeedBound a (F / Real.sqrt k))
    (hD : dist a b ≤ D * Real.sqrt k)
    (hw : nodeStage.Smooth (2 * Real.log k / k) (F / Real.sqrt k) a w)
    (hy : dist w y ≤ F / Real.sqrt k) :
    Reads a b y k F D η := by
  have qr : 0 < Real.log k := by linarith
  intro C hC σ hσ
  have bd := budget_w hP hk hr hF h ha hD hw hC hσ
  rw [← sub_zero (σ * _)]
  refine (abs_sub_le _ (σ * delta a b w k C) 0).trans ?_
  rw [sub_zero, add_comm]
  refine add_le_add bd ?_
  rw [← mul_sub, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hσ).trans ?_
  rw [delta, delta, ← sub_div, abs_div, abs_of_pos qr, sub_sub_sub_comm]
  gcongr
  rw [show 4 * F * D = 2 * F * D + 2 * F * D by ring]
  exact (abs_sub _ _).trans (add_le_add
    (proxy_error hk hF hD hy _) (proxy_error hk hF hD hy _))

private lemma exists_reads (hP : Matches P) (hk : 0 < k) (hr : 1 ≤ Real.log k)
    (hF : 0 ≤ F) (h : Feather P a b η) (ha : DilationSpeedBound a (F / Real.sqrt k))
    (hD : dist a b ≤ D * Real.sqrt k)
    (g : Bond) (hg : ∀ s : ℝ, |s| ≤ 2*k → (a.dial s).Close g k) :
    ∃ y : X, y.Maxwell ∧ y.Close g k ∧ Reads a b y k F D η := by
  have qr : 0 < Real.log k := by linarith
  have dpos : 0 < 2 * Real.log k / k := by positivity
  obtain ⟨w, hw, hw'⟩ := nodeStage.screen (a := a) h.edge.1 dpos
    (p := F / Real.sqrt k) fun s => by rw [dist_comm]; exact ha.2 s
  obtain ⟨y, ⟨hm,hg⟩, hy⟩ := hw' hk (_ ∩ _) Set.inter_subset_left
    (StateSpace.geoconvex_Maxwell.inter (StateSpace.geoconvex_close g k))
    ((StateSpace.isClosed_Maxwell.inter (StateSpace.isClosed_close g k)).isComplete)
    fun s hs => ⟨StateSpace.Maxwell.dial h.edge.1 s, hg s hs⟩
  refine ⟨y, hm, hg, reads_y hP hk hr hF h ha hD hw (hy.trans ?_)⟩
  rw [show 2 * Real.log k / k * k / 2 = Real.log k by field_simp, Real.exp_neg, Real.exp_log hk]
  refine (mul_le_mul_of_nonneg_right (radius hk hr hF) (by positivity)).trans ?_
  field_simp
  rw [Real.sq_sqrt hk.le]

end

/-- Convenient diameter form of close_bounds. -/
public lemma close_diam [StateLaws] {ι : Type} [Finite ι] (w : ℝ) (a b : Bond) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {k : ℝ} {x y : StateSpace A t ι}, 1 ≤ k → x.Close a k → y.Close b k →
        dist x y ≤ D * Real.sqrt k := by
  obtain ⟨M, hM⟩ := StateSpace.close_bounds (ι := ι) w (a + b)
  refine ⟨Real.sqrt M + Real.sqrt M, by positivity, ?_⟩
  intro A _ _ t ht k x y hk hx hy
  have bound (z : StateSpace A t ι) (hz : z.Close (a + b) k) :
      dist z.val (AmbientSpace.step A t ι 0) ≤ Real.sqrt M * Real.sqrt k := by
    rw [← Real.sqrt_mul' M (by linarith)]
    apply Real.le_sqrt_of_sq_le
    simpa [max_eq_right hk] using (hM ht hz).2
  rw [add_mul]
  exact (dist_triangle_right x.val y.val _).trans
    (add_le_add (bound x (relax hx (Bond.add_left a b))) (bound y (relax hy (Bond.add_right a b))))

variable {α : Type} {A : α → Arena} {t : Therm}

/-- Uniformly localized nodes. -/
@[expose] public def Nest (l : Filter α) (k : α → ℝ) (a : ∀ i, ComplexState (A i) t Unit) : Prop :=
  ∃ b, ∀ᶠ i in l, (a i).Maxwell ∧ (a i).Close b (k i)

variable {l : Filter α} {k η : α → ℝ} {P : PairGauge}

private lemma cash {a b y : ∀ i, ComplexState (A i) t Unit} {F D : ℝ}
    (hk : Tendsto k l atTop) (hη : Tendsto (fun i => k i / Real.log (k i) * η i) l (𝓝 0))
    (hy : ∀ᶠ i in l, Reads (a i) (b i) (y i) (k i) F D (η i)) {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun i => delta (a i) (b i) (y i) (k i) C) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨σ, hs, hs', ht⟩ : ∃ σ : ℝ, 0 < σ ∧ |σ| ≤ 1 ∧ budget F D C σ 0 < σ * ε := by
    have h0 : Tendsto (fun s : ℝ => s * (4 * F * reach F D C * (2*C))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul, id] using
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := 0) (s := Set.Ioi (0 : ℝ)))).mul_const
          (4 * F * reach F D C * (2*C))
    obtain ⟨s, hs, hs'⟩ := ((h0.eventually (gt_mem_nhds hε)).and
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT one_pos))).exists
    refine ⟨s, hs'.1, by rw [abs_of_pos hs'.1]; exact hs'.2, ?_⟩
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hs hs'.1)
    unfold budget
    ring
  have hb := (show Continuous (budget F D C σ) by unfold budget; fun_prop).tendsto 0
  have hlim := (hb.comp hη).add (tendsto_const_nhds.div_atTop
    (a := 4 * F * D) (Real.tendsto_log_atTop.comp hk))
  rw [add_zero] at hlim
  filter_upwards [hy, hlim.eventually (gt_mem_nhds ht)] with i hread hlow
  rw [Real.dist_eq, sub_zero]
  apply lt_of_mul_lt_mul_left _ hs.le
  rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs]
  exact (hread C hC σ hs').trans_lt hlow

/-- Reduced form of a pair for G.4. -/
public structure Wing (P : PairGauge) (l : Filter α) (k : α → ℝ)
    (a b : ∀ i, ComplexState (A i) t Unit) : Prop where
  fst : Nest l k a
  snd : Nest l k b
  slow : ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ i in l, DilationSpeedBound (a i) (F / Real.sqrt (k i))
  low : ∃ η : α → ℝ, Tendsto (fun i => k i / Real.log (k i) * η i) l (𝓝 0) ∧
    ∀ᶠ i in l, Feather P (a i) (b i) (η i)

/-- A sweep node: uniformly localized with negligible change in Q
between sweep endpoints `±Ck`. -/
public theorem Wing.proxy [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold] [∀ i, (A i).Spry]
    [Kinetic] [FirstVariation]
    (hP : Matches P) (hk : Tendsto k l atTop)
    {a b : ∀ i, ComplexState (A i) t Unit} (h : Wing P l k a b) :
    ∃ y : ∀ i, ComplexState (A i) t Unit, Nest l k y ∧ ∀ C : ℝ, 0 ≤ C →
      Tendsto (fun i => delta (a i) (b i) (y i) (k i) C) l (𝓝 0) := by
  obtain ⟨⟨c, ha⟩, ⟨d, hb⟩, ⟨F, hF, hs⟩, η, hη, hp⟩ := h
  obtain ⟨D, -, hD⟩ := close_diam (ι := Unit × Bool) t.width c d
  obtain ⟨g, hg⟩ := StateSpace.dial_close (ι := Unit × Bool) t.width c 2
  let OK (i) (y : ComplexState (A i) t Unit) :=
    y.Maxwell ∧ y.Close g (k i) ∧ Reads (a i) (b i) y (k i) F D (η i)
  let y (i) := Classical.epsilon (OK i)
  have ev : ∀ᶠ i in l, OK i (y i) := by
    filter_upwards [hk.eventually (eventually_ge_atTop 1),
      (Real.tendsto_log_atTop.comp hk).eventually (eventually_ge_atTop 1),
      ha, hb, hs, hp] with i hi hr hx hy hv h
    apply Classical.epsilon_spec
    exact exists_reads hP (zero_lt_one.trans_le hi) hr hF h hv
      (hD le_rfl hi hx.2 hy.2) g fun s he => hg le_rfl hx.2 (by rwa [max_eq_right hi])
  exact ⟨y, ⟨g, ev.mono fun _ hz => ⟨hz.1, hz.2.1⟩⟩,
    fun _ => cash hk hη (ev.mono fun _ hz => hz.2.2)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
