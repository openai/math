module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.BrownianExit
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PlaneCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.DirichletProblem


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open Set Metric Filter MeasureTheory OAI.Analysis.Harmonic Real
open scoped Topology

/-- Uniformly dense holes; constants needn't be sharp. -/
@[expose] public def Tubes (D r : ℝ) (s : Set ℂ) : Prop :=
  ∀ y ∈ s, ∃ p, dist y p ≤ D ∧ ∀ x ∈ closure s, r ≤ dist x p

variable {s : Set ℂ} {D : ℝ}

public lemma ExteriorBallDomain.inter {t} (hs : ExteriorBallDomain s) (ht : ExteriorBallDomain t) : ExteriorBallDomain (s ∩ t) := by
  refine ⟨hs.isOpen.inter ht.isOpen, hs.bounded.subset inter_subset_left, fun z hz => ?_⟩
  rcases frontier_inter_subset _ _ hz with h | h
  · obtain ⟨p, n, d⟩ := hs.tangent z h.1
    exact ⟨_, n, d.mono_right inter_subset_left⟩
  · obtain ⟨p, n, d⟩ := ht.tangent z h.2
    exact ⟨_, n, d.mono_right inter_subset_right⟩

public lemma ball_bay (z : ℂ) (r : ℝ) : ExteriorBallDomain (ball z r) :=
  convBay isOpen_ball isBounded_ball (convex_ball z r)

namespace WireEmbedding

lemma local_gain (hs : ExteriorBallDomain s)
    {y p : ℂ} (hy : y ∈ s) {R L : ℝ} (Ly : 1 ≤ log R - log (dist y p))
    (dy : dist y p < R) (hl : 1 ≤ L)
    (hne : ∀ x ∈ closure s, x ≠ p)
    (bound : ∀ x ∈ closure s, log R - log (dist x p) ≤ L)
    {u T : ℂ → ℝ} (hu : OAI.Analysis.Harmonic.Subharmonic u (closure s)) (ht : OAI.Analysis.Harmonic.Subharmonic (-T) (closure s))
    (sq : ∀ x ∈ closedBall p R, T x ^ 2 ≤ 1 / (64*L)) (ty : T y = 0)
    (high : ∀ x ∈ closure s, u x ≤ exp (T x))
    (low : ∀ x ∈ frontier s, 2 * u x ≤ exp (T x)) :
    u y < 1 := by
  have lp := zero_lt_one.trans_le hl
  have rp := dist_nonneg.trans_lt dy
  let g (x : ℂ) := log R - log (dist x p)
  have hg : OAI.Analysis.Harmonic.Subharmonic g (closure s) := by
    refine (OAI.Analysis.Harmonic.Subharmonic.const _).add (OAI.Analysis.Harmonic.Subharmonic.harmonicOnNhd ?_)
    intro x hx
    simp only [dist_eq_norm]
    exact ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
      (sub_ne_zero.mpr (hne x hx))).neg
  let F (x : ℂ) := u x + -(T x) + (1 / (4*L)) * g x
  have hF : OAI.Analysis.Harmonic.Subharmonic F (closure s) := (hu.add ht).add (hg.nonneg_mul (by positivity))
  have e64 : 1 / (64*L) ≤ 1/64 := by gcongr; linarith
  suffices s : F y ≤ 1 + 1 / (64*L) by
    unfold F at s
    have l : 1 / (64*L) < 1/(4*L) := by gcongr; norm_num
    rw [ty, neg_zero, add_zero] at s
    exact lt_of_add_lt_add_right <| s.trans_lt <| add_lt_add_right
      (l.trans_le <| le_mul_of_one_le_right (by positivity) Ly) _
  refine (hs.inter (ball_bay p R)).max_principle
    (hF.mono (closure_mono inter_subset_left)) _ ?_ _ (subset_closure ⟨hy, dy⟩)
  intro x hx
  have cl := closure_mono inter_subset_left hx.1
  have sqx := sq x (closure_ball_subset_closedBall (closure_mono inter_subset_right hx.1))
  have tiny : |T x| ≤ 1/8 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    exact sqx.trans (e64.trans (by norm_num))
  have err := (le_abs_self _).trans <| (abs_exp_sub_one_sub_id_le
    (tiny.trans (by norm_num))).trans sqx
  unfold F
  rcases frontier_inter_subset _ _ hx with h | h
  · have quarter : 1 / (4*L) * g x ≤ 1/4 :=
      (mul_le_mul_of_nonneg_left (bound x cl) (by positivity)).trans (by apply le_of_eq; field_simp)
    linarith only [quarter, (abs_le.mp tiny).1, low _ h.1, err, add_one_le_exp (T x)]
  · have hx := h.2
    rw [frontier_ball _ rp.ne', mem_sphere] at hx
    have zero : g x = 0 := sub_eq_zero.mpr (by rw [hx])
    rw [zero, mul_zero]
    linarith only [high x cl, err]

@[expose] public def width (D C : ℝ) := 8 * (D + exp 1 * D) * √(1 + log D + C)

variable {C k : ℝ}

public lemma wide (hd : 1 ≤ D) (hc : 0 < C) : 1 ≤ width D C := by
  have log := log_nonneg hd
  refine one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num)
      (hd.trans (le_add_of_nonneg_right (by positivity))))
    (one_le_sqrt.mpr (by linarith))

lemma tilted (hs : ExteriorBallDomain s) (hd : 1 ≤ D) (hc : 0 < C) (hk : 1 ≤ k)
    (tubes : Tubes D (holeRadius C k) s)
    {u T : ℂ → ℝ} (hu : OAI.Analysis.Harmonic.Subharmonic u (closure s))
    (ht : OAI.Analysis.Harmonic.Subharmonic (-T) (closure s))
    (lip : ∀ x y, |T x - T y| ≤ dist x y / (width D C * √k))
    (boundary : ∀ x ∈ frontier s, u x ≤ exp (T x)) {z} (hz : z ∈ s) :
    u z ≤ 2 * exp (T z) := by
  by_contra! bad
  have tc : ContinuousOn T (closure s) := by simpa using ht.continuousOn.neg
  obtain ⟨y, hy, max⟩ := hs.compact.exists_isMaxOn ⟨_, subset_closure hz⟩
    (hu.continuousOn.div tc.rexp (fun x _ => (exp_pos _).ne'))
  have high : 2 * exp (T y) < u y :=
    (lt_div_iff₀ (exp_pos _)).mp (((lt_div_iff₀ (exp_pos _)).mpr bad).trans_le
      (max (subset_closure hz)))
  have pos : 0 < u y := lt_trans (by positivity) high
  have yi : y ∈ s := by
    by_contra n
    linarith only [boundary y ⟨hy, fun m => n (interior_subset m)⟩, high, exp_pos (T y)]
  obtain ⟨p, d, gap⟩ := tubes y yi
  let R := exp 1 * D
  let b := 1 + log D + C
  have bd : 1 ≤ b := by unfold b; linarith [log_nonneg hd]
  have DR : D < R := lt_mul_of_one_lt_left (by positivity) (one_lt_exp_iff.mpr one_pos)
  have gap' (x) (hx : x ∈ closure s) := (hole_pos _ _).trans_le (gap x hx)
  have lr : log R = 1 + log D := by
    unfold R
    rw [ log_mul (by positivity) (by positivity), log_exp]
  apply lt_irrefl (1:ℝ)
  calc
    1 = (u y)⁻¹ * u y := (inv_mul_cancel₀ pos.ne').symm
    _ < 1 := ?_
  refine local_gain hs yi ?_ (d.trans_lt DR) (one_le_mul_of_one_le_of_one_le bd hk)
    (fun x hx => dist_pos.mp (gap' x hx)) ?_ (hu.nonneg_mul (by positivity))
    (T := fun x => T x - T y) ?_ ?_ (sub_self _) ?_ ?_
  · rw [lr]
    linarith only [log_le_log (gap' y hy) d]
  · intro x hx
    rw [lr]
    have f := log_le_log (hole_pos _ _) (gap x hx)
    rw [holeRadius, log_exp] at f
    unfold b
    have := log_nonneg hd
    linear_combination f + (1 + log D) * hk
  · exact (ht.add_const (T y)).congr (by intro x hx; simp; ring)
  · intro x hx
    have r : 0 < R := lt_trans (by positivity) DR
    rw [← sq_abs]
    calc
      _ ≤ ((D+R)/(width D C * √k))^2 := by
        have w := wide hd hc
        gcongr
        apply (lip x y).trans
        gcongr
        rw [add_comm]
        exact (dist_triangle_right _ _ _).trans (add_le_add hx d)
      _ = _ := by
        change ((D+R)/(8*(D+R)*√b*√k))^2 = _
        field_simp
        rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
        ring
  · intro x hx
    rw [exp_sub, ← div_eq_inv_mul]
    exact (div_le_div_iff₀ pos (exp_pos _)).mpr (by
      simpa [mul_comm] using (div_le_div_iff₀ (exp_pos _) (exp_pos _)).mp (max hx))
  · intro x hx
    rw [exp_sub, ← div_eq_inv_mul, ← mul_div_assoc, div_le_div_iff₀ pos (exp_pos _)]
    linear_combination (exp (T x)) * high.le + (2*exp (T y)) * (boundary x hx)

def tilt (A : ℝ) (z a x : ℂ) := (a * (x-z) / A).re

lemma tilt_c (A : ℝ) (z a : ℂ) : Continuous (tilt A z a) := by
  unfold tilt; fun_prop

variable {z : ℂ} {μ : Measure ℂ}

lemma mgf [Perron] (hs : ExteriorBallDomain s) (hd : 1 ≤ D) (hc : 0 < C) (hk : 1 ≤ k)
    (tubes : Tubes D (holeRadius C k) s) (hz : z ∈ s) (law : HasLaw s z μ)
    (a : ℂ) (ha : ‖a‖ = 1) :
    (∫ x, exp (tilt (width D C * √k) z a x) ∂μ) ≤ 2 := by
  let A := width D C * √k
  let T := tilt A z a
  obtain ⟨u, uc, h, m, e⟩ := Perron.extend hs (tilt_c A z a).rexp.continuousOn
  have eq : u =ᵐ[μ] fun x => exp (T x) := law.support.mono fun _ hx => e hx
  change (∫ x, exp (T x) ∂μ) ≤ 2
  rw [← integral_congr_ae eq, law.mean uc h m]
  have tz : T z = 0 := by simp [T, tilt]
  rw [show 2 = 2*exp (T z) by rw [tz, exp_zero, mul_one]]
  have ap : 0 < A := by have := wide hd hc; unfold A; positivity
  refine tilted hs hd hc hk tubes
    (OAI.Analysis.Harmonic.Subharmonic.of_interior uc (by rwa [hs.int_cl])) ?_ ?_ (fun _ hx => (e hx).le) hz
  · exact OAI.Analysis.Harmonic.Subharmonic.harmonicOnNhd (fun x hx =>
      ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div_const).harmonicAt_re.neg)
  · intro x y
    rw [tilt, tilt, ← Complex.sub_re, ← sub_div, ← mul_sub, sub_sub_sub_cancel_right]
    apply (Complex.abs_re_le_norm _).trans
    simp [ha, abs_of_pos ap, dist_eq_norm]
    exact le_rfl

def aim : Bool × Bool → ℂ
  | (false, false) => 1
  | (false, true) => -1
  | (true, false) => -Complex.I
  | (true, true) => Complex.I

lemma aim_norm (i) : ‖aim i‖ = 1 := by
  rcases i with ⟨_|_, _|_⟩ <;> simp [aim]

lemma faces (v : ℂ) : ∃ i, ‖v‖ / 2 ≤ (aim i * v).re := by
  by_contra! h
  have a := h (false, false)
  have b := h (false, true)
  have c := h (true, false)
  have d := h (true, true)
  simp [aim] at a b c d
  exact lt_irrefl _ <| calc
    ‖v‖ ≤ _ := Complex.norm_le_abs_re_add_abs_im v
    _ < ‖v‖/2 + ‖v‖/2 := by
      rw [abs_eq_max_neg, abs_eq_max_neg]
      gcongr <;> exact max_lt (by assumption) (by assumption)
    _ = _ := by ring

public lemma exponential [Perron] (hs : ExteriorBallDomain s) (hd : 1 ≤ D) (hc : 0 < C) (hk : 1 ≤ k)
    (tubes : Tubes D (holeRadius C k) s) (hz : z ∈ s) (law : HasLaw s z μ) :
    (∫ x, exp (dist x z / (2 * width D C * √k)) ∂μ) ≤ 8 := by
  rw [mul_assoc]
  let A := width D C * √k
  have ap : 0 < A := by have := wide hd hc; unfold A; positivity
  have hi (i) : Integrable (fun x => exp (tilt A z (aim i) x)) μ :=
    law.integrable hs (tilt_c A z _).rexp.continuousOn
  calc
    _ ≤ ∫ x, ∑ i, exp (tilt A z (aim i) x) ∂μ := by
      apply integral_mono (law.integrable hs (by fun_prop)) (integrable_finsetSum _ fun i _ => hi i)
      intro x
      obtain ⟨i, h⟩ := faces (x-z)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => (exp_pos _).le) (Finset.mem_univ i))
      apply exp_le_exp.mpr
      rw [dist_eq_norm, ← div_div, tilt, Complex.div_ofReal_re]
      exact div_le_div_of_nonneg_right h ap.le
    _ ≤ ∑ _i : Bool × Bool, (2:ℝ) := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      exact Finset.sum_le_sum fun i _ => mgf hs hd hc hk tubes hz law _ (aim_norm i)
    _ = _ := by norm_num

public lemma perforation (hs : ExteriorBallDomain s) (r) (hr : 0 < r)
    (L : Basis) (hL : ‖L.toContinuousLinearMap‖ ≤ D) (u : ℂ) :
    let t := perforate s (fun n => u + L (inc n)) r
    ExteriorBallDomain t ∧ Tubes D r t := by
  rw [perforate_eq]
  refine ⟨holes_bay hs (closed_grid L u).isClosed_range hr, fun y _ => ?_⟩
  let v := L.symm (y-u)
  let n : Plane ℤ := fun i => ⌊v i⌋
  have d : ‖v - inc n‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    exact (le_of_eq (abs_of_nonneg (sub_nonneg.mpr (Int.floor_le (v i))))).trans
      (Int.fract_lt_one (v i)).le
  refine ⟨u + L (inc n), ?_, fun _ hx => holes_gap hx ⟨n, rfl⟩⟩
  rw [dist_eq_norm, ← sub_sub, ← L.apply_symm_apply (y-u), ← map_sub]
  exact (L.toContinuousLinearMap.le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) d).trans hL)

open Wiener

lemma crossing (hs : ExteriorBallDomain s) {ω : Paths} (start : move z ω 0 = z)
    (leaves : ∃ t, move z ω t ∉ s) (R : ℝ) (rp : 0 < R)
    (big : R < maximum s z ω) :
    z ∈ s ∧ R ≤ dist (landing (s ∩ ball z R) z ω) z := by
  obtain ⟨t, ht, e⟩ := (maximum_greatest s z ω).1
  have far : move z ω t ∉ ball z R := not_lt.mpr (big.le.trans e.ge)
  have pos : 0 < t := pos_of_ne_zero fun zt =>
    far (by rw [zt, start]; exact mem_ball_self rp)
  have l := least hs.isOpen leaves
  refine ⟨by_contradiction fun n =>
    (pos.trans_le ht).not_ge (l.2 (by simp [start, n])), ?_⟩
  let a := s ∩ ball z R
  have miss : move z ω t ∉ a := fun h => far h.2
  have j := least (hs.isOpen.inter isOpen_ball) ⟨t, miss⟩
  by_contra! near
  have outside : move z ω (stop a z ω) ∉ s := fun m => j.1 ⟨m, near⟩
  have eq : stop a z ω = t := le_antisymm (j.2 miss) (le_trans ht (l.2 outside))
  exact far (eq ▸ (show move z ω (stop a z ω) ∈ ball z R from near))

lemma stopped [Perron] (hs : ExteriorBallDomain s) (hd : 1 ≤ D) (hc : 0 < C) (hk : 1 ≤ k)
    (tubes : Tubes D (holeRadius C k) s)
    {P} (hP : Law P) (z : ℂ) (A) (ha : 1 ≤ A) :
    (P.prod P).real {ω | 2 * width D C * A * √k < maximum s z ω} ≤
      8 * exp (-1 * A) := by
  let R := 2 * width D C * A * √k
  have w := wide hd hc
  have rp : 0 < R := by unfold R; positivity
  let a := s ∩ ball z R
  have g : ExteriorBallDomain a := hs.inter (ball_bay z R)
  have := hP.prob
  have cross : ∀ᵐ ω ∂P.prod P, R < maximum s z ω →
      z ∈ s ∧ R ≤ dist (landing a z ω) z := by
    filter_upwards [hP.starts z, hP.leaves hs.bounded z] with ω h h'
    exact crossing hs h h' R rp
  by_cases hz : z ∈ s
  swap
  · have null := (measureReal_eq_zero_iff (μ := P.prod P)
      (s := {ω | R < maximum s z ω}) (by finiteness)).mpr (by
        rw [← compl_compl {ω | R < maximum s z ω}, ← mem_ae_iff]
        filter_upwards [cross] with ω h
        exact fun b => hz (h b).1)
    exact null.trans_le (by positivity)
  have za : z ∈ a := ⟨hz, mem_ball_self rp⟩
  have tubs : Tubes D (holeRadius C k) a := by
    intro y hy
    obtain ⟨p, d, h⟩ := tubes y hy.1
    exact ⟨p, d, fun _ hx => h _ (closure_mono inter_subset_left hx)⟩
  have law := hP.harmonic g.isOpen g.bounded za
  let f (x : ℂ) := exp (dist x z / (2 * width D C * √k))
  rw [neg_one_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀' (exp_pos _)]
  have fc : Continuous f := by unfold f; fun_prop
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => (exp_pos _).le)
    (law.integrable g fc.continuousOn) (exp A)).trans (exponential g hd hc hk tubs za law))
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rw [measureReal_def, measureReal_def, Measure.map_apply (landing_m g.isOpen z)
    (measurableSet_le measurable_const fc.measurable)]
  refine ENNReal.toReal_mono (by finiteness) (measure_mono_ae ?_)
  filter_upwards [cross] with ω h b
  exact exp_le_exp.mpr ((le_div_iff₀' (by positivity)).mpr
    ((show 2 * width D C * √k * A = R by unfold R; ring).le.trans (h b).2))

end WireEmbedding

open Wiener

public theorem brownian_holds [Perron] : Brownian where
  exists_law := Wiener.exists_law
  prob := Law.prob
  first_exit s hs hb z _ h := by
    filter_upwards [h.starts z, h.leaves hb z] with ω st e
    exact ⟨st, least hs e, maximum_greatest ..⟩
  measurable _ hs z := ⟨stop_m hs z, landing_m hs z, maximum_m hs z⟩
  harmonic hs hb _ hz _ h := h.harmonic hs hb hz
  exit_law hs _ _ _ he _ h := h.exit_law hs he
  tail C B hc := by
    let D := max 1 B
    have hd : 1 ≤ D := le_max_left ..
    have w := WireEmbedding.wide hd hc
    refine ⟨2 * WireEmbedding.width D C, 8, 1, by positivity, by norm_num, one_pos,
      fun k hk L hL Ω ho hb hv u => ?_⟩
    obtain ⟨hs, tubes⟩ := WireEmbedding.perforation (convBay ho hb hv) _ (hole_pos C k) L
      (hL.trans (show B ≤ D from le_max_right ..)) u
    exact ⟨hs, fun z _ h => WireEmbedding.stopped hs hd hc hk tubes h z⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
