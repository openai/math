module

public import OAI.NumberTheory.Langlands.Search.Upper.Rays
import OAI.NumberTheory.Langlands.Search.Cov
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Pricing high levels

A universal Gaussian Mills bound at reference scale `T`:
`t φ(t) ≤ T² Q(t) + 2 φ(T)/T` for `t ≥ 0`. This permits proxy
prices even without estimating the proxy standard deviation.
Here `Q` denotes the normal tail.
-/

namespace OAI.NumberTheory.Langlands.Search.Upper

open Combinatorics.Langlands
open Real MeasureTheory ProbabilityTheory Filter Set

variable {g n : ℕ}

private noncomputable def Q (x : ℝ) := (gaussianReal 0 1).real (Ici x)

local notation "φ" => gaussianPDFReal 0 1

private theorem Q_der (x : ℝ) : HasDerivAt Q (-φ x) x := by
  have i := integrable_gaussianPDFReal 0 1
  have eq : Q = fun u => (∫ y in u..0, φ y) + (∫ y in Ioi 0, φ y) := by
    ext u
    rw [Q, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
      integral_Ici_eq_integral_Ioi, intervalIntegral.integral_interval_add_Ioi
        i.integrableOn i.integrableOn]
  rw [eq]
  have c : Continuous φ := continuous_iff_continuousAt.mpr fun _ =>
    (normal_deriv _).continuousAt
  exact (intervalIntegral.integral_hasDerivAt_left (c.intervalIntegrable ..)
    (c.stronglyMeasurableAtFilter ..) c.continuousAt).add_const _

private theorem slope {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) {a b : ℝ} (hab : a ≤ b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ f b = f a + f' x * (b-a) := by
  rcases hab.eq_or_lt with rfl | lt
  · exact ⟨a,le_rfl,le_rfl,by ring⟩
  obtain ⟨x,⟨l,r⟩,e⟩ := exists_hasDerivAt_eq_slope f f' lt
    (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => h x)
  refine ⟨x,l.le,r.le,?_⟩
  rw [e, div_mul_cancel₀ _ (sub_pos.mpr lt).ne']
  ring

private theorem universal {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) :
    t * φ t ≤ r^2 * Q t + 2 * φ r / r := by
  let f x := x * φ x - (r^2 - 1)*Q x
  have der : ∀ x, HasDerivAt f ((r^2 - x^2)*φ x) x := by
    intro x
    exact (((hasDerivAt_id' x).mul (normal_deriv x)).sub
      ((Q_der x).const_mul _)).congr_deriv (by ring)
  have max : f t ≤ f r := by
    rcases le_total t r with h|h
    · obtain ⟨x,l,u,e⟩ := slope der h
      rw [e]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ (ht.trans l) u _))
        (gaussianPDFReal_nonneg ..)) (sub_nonneg.mpr h))
    · obtain ⟨x,l,u,e⟩ := slope der h
      rw [e]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_pow_left₀ hr.le l _))
          (gaussianPDFReal_nonneg ..)) (sub_nonneg.mpr h))
  have lo : r * φ r - φ r / r ≤ r^2 * Q r := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mills_lower hr) (sq_nonneg r))
    apply le_of_eq
    field_simp
  have hi : Q r ≤ φ r / r := mills_upper hr
  have nn : 0 ≤ Q t := measureReal_nonneg
  dsimp [f] at max
  rw [mul_div_assoc]
  linarith only [max,lo,hi,nn]

private theorem pdf_bound (g n : ℕ) {z t : ℝ} (h : target g n z ≤ t) :
    φ t ≤ exp (-z) * tailBase g n := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [tailBase, ← exp_add]
  have c : (√(2*π))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by linarith [two_le_pi]))
  refine (mul_le_of_le_one_left (exp_pos _).le c).trans (exp_le_exp.mpr ?_)
  rw [target, ← le_sub_iff_add_le', div_le_iff₀ (T_pos' ..)] at h
  linarith only [h, sq_nonneg (t - T g n)]

variable {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice S] [Ranked S] [CutOK S]
variable {p : Cfg g n} {H : Score L → Score S}

private theorem rank_tail (lift : IsGLift p.Λ H) {f} (hf : Score.L2 f)
    (hp : 0 < rms f) (x : ℝ) :
    rk ((H f).ge x) = Q (x*p.Λ/rms f) := by
  have sp := div_pos hp lift.pos
  have var : f.pair f / (den L * p.Λ^2) = (rms f / p.Λ)^2 := by
    rw [div_pow, rms, sq_sqrt (div_nonneg (Score.pair_self_nonneg f) lift.den_pos.le), div_div]
  have law : (H f).law = (gaussianReal 0 1).map (fun y => y * (rms f / p.Λ)) := by
    rw [lift.law hf, gaussianReal_map_mul_const, mul_zero, mul_one, var]
    congr 1
    ext
    exact coe_toNNReal _ (sq_nonneg _)
  rw [← Score.law_real_Ici, law, Q]
  have eq : (fun y => y * (rms f / p.Λ)) ⁻¹' Ici x = Ici (x*p.Λ/rms f) := by
    ext y
    rw [mem_preimage, mem_Ici, mem_Ici, ← div_le_iff₀ sp, div_div_eq_mul_div]
  rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ici, eq]
  rfl

private theorem rank_exact (lift : IsGLift p.Λ H) (hc : 0 < p.c) {y} (hy : IsSpike p y)
    (z : ℝ) :
    rk (level g n H y z) = Q (target g n z) := by
  have sp := p.σ_pos hc
  have eq : rms y = p.σ := by
    rw [rms,hy.sq,mul_div_cancel_left₀ _ lift.den_pos.ne', sqrt_sq sp.le]
  rw [level, rank_tail lift hy.range.l2 (by rw [eq]; exact sp), eq, high_eq p hc]
  congr 1
  have := lift.pos
  field_simp

private theorem rank_bill (lift : IsGLift p.Λ H) (hc : 0 < p.c)
    {f} (hf : Score.L2 f) {z} (hz : 0 < (T g n : ℝ)^2 + z) :
    φ (high g n z * p.Λ / rms f) * p.m / (rms f * p.Λ) * ((T g n : ℝ)^2 + z) ≤
      (T g n : ℝ)^2 * rk (level g n H f z) + 2*(tailBase g n / T g n) := by
  have ht := T_pos' g n
  have hi : 0 < high g n z :=
    (mul_pos_iff_of_pos_left (ray_pos g n)).mp (by rwa [ray_height])
  have lp := lift.pos
  have mp := p.m_pos hc
  have nn : 0 ≤ rms f := sqrt_nonneg _
  rcases nn.eq_or_lt with hr | hr
  · rw [← hr, zero_mul, div_zero, zero_mul]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (rk_nonneg _))
      (mul_nonneg (by norm_num) (div_nonneg (pos_base ..).le ht.le))
  let t := high g n z * p.Λ / rms f
  calc
    _ = t * φ t := by
      rw [← ray_height, ray_eq hc]
      unfold t
      field_simp
    _ ≤ _ := by
      rw [level, rank_tail lift hf hr]
      apply (universal (by unfold t; positivity) ht).trans
      rw [mul_div_assoc]
      have bound : φ (T g n) ≤ tailBase g n := by
        simpa using pdf_bound g n (show target g n 0 ≤ T g n by simp [target])
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right bound ht.le) (by norm_num))

/-! ### Scale conditions -/

public structure Tariff (g n : ℕ) (z : ℝ) : Prop where
  tiny : tolerance n ≤ 1/2
  ample : |z| + 2 ≤ tolerance n * (T g n : ℝ)^2
  burr : burr g n ≤ tolerance n * (tailBase g n / T g n)
  pay : (8*exp (-(z-1)) + 12) * tolerance n * (tailBase g n / T g n) ≤ fee g n

public theorem tariff {I : Type} (d : Setup I) (z : ℝ) :
    ∀ᶠ w in d.W.f, Tariff d.g (d.n w.2) z := by
  filter_upwards [
    (degTol d).le (d.degConst (by norm_num : (0:ℝ)<1/2)) (by norm_num),
    (d.degConst (by positivity : 0 < |z|+2)).le ((degTol d).mul (d.degT.pow 2))
      (by push_cast; linarith),
    protect (d.degT.div (degTol d)),
    ((d.degConst (by positivity : 0 < 8*exp (-(z-1)) + 12)).mul (degTol d)).le
      (degTol d).sqrt (by norm_num)] with w tiny ample burr pay
  have ht := T_pos' d.g (d.n w.2)
  have hq := pos_base d.g (d.n w.2)
  refine ⟨tiny, ample, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀' (pos_tol _)] at burr
    rw [← mul_div_assoc, le_div_iff₀' ht]
    exact burr.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hq.le
      (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))) (pos_tol _).le)
  · rw [fee, mul_comm _ (√_)]
    exact mul_le_mul_of_nonneg_right pay (div_pos hq ht).le

variable {z : ℝ}

private theorem Tariff.range (s : Tariff g n z) :
    (T g n : ℝ)^2 / 2 + 1 ≤ (T g n : ℝ)^2 + z ∧
      (T g n : ℝ)^2 + z ≤ 3/2 * (T g n : ℝ)^2 := by
  have h := s.ample.trans (mul_le_mul_of_nonneg_right s.tiny (sq_nonneg _))
  constructor <;> linarith only [h, le_abs_self z, neg_abs_le z]

public theorem Tariff.high_range (s : Tariff g n z) : high g n z ∈ Icc 0 1 := by
  rw [mem_Icc, ← mul_le_mul_iff_right₀ (ray_pos g n),
    ← mul_le_mul_iff_right₀ (ray_pos g n) (b := high g n z),
    ray_height,mul_zero,mul_one]
  exact ⟨le_trans (by positivity) s.range.1,
    s.range.2.trans (by rw [ray,mul_comm]; gcongr; linarith)⟩

private theorem tail_lo (s : Tariff g n z) :
    Q (target g n (z-tolerance n)) ≤ 2 * exp (-(z-1)) * (tailBase g n / T g n) := by
  have ht := T_pos' g n
  have c : (T g n : ℝ)/2 ≤ target g n (z-tolerance n) := by
    rw [target, ← sub_le_iff_le_add', le_div_iff₀ ht]
    linarith only [s.tiny, s.range.1]
  have d := (target_strictMono g n).monotone
    (show z-1 ≤ z-tolerance n by linarith only [s.tiny])
  calc
    _ ≤ φ _ / _ := mills_upper ((half_pos ht).trans_le c)
    _ ≤ (exp (-(z-1))*tailBase g n) / ((T g n : ℝ)/2) :=
      div_le_div₀ (mul_nonneg (exp_pos _).le (pos_base ..).le)
        (pdf_bound g n d) (half_pos ht) c
    _ = _ := by ring

private theorem tail_band (s : Tariff g n z) :
    Q (target g n (z-tolerance n)) - Q (target g n (z+tolerance n)) ≤
      2 * exp (-(z-1)) * tolerance n * (tailBase g n / T g n) := by
  have tp := pos_tol n
  have mo := (target_strictMono g n).monotone
  have h := mo (show z-tolerance n ≤ z+tolerance n by linarith)
  obtain ⟨x,l,_,e⟩ := slope Q_der h
  rw [e, sub_add_cancel_left, neg_mul, neg_neg]
  have d := mo (show z-1 ≤ z-tolerance n by linarith only [s.tiny])
  apply le_trans (mul_le_mul_of_nonneg_right (pdf_bound g n (d.trans l))
    (sub_nonneg.mpr h))
  unfold target
  exact le_of_eq (by ring)

omit [CutOK S] in
private theorem sandwich {w x y u : S} (h : y ≤ x) (k : x ≤ w) :
    rdist x u ≤ rk w - rk y + gap y u + gap u w := by
  have e : gap x y = rk x - rk y := by rw [gap_eq, sup_of_le_left h]
  have f : gap w x = rk w - rk x := by rw [gap_eq, sup_of_le_left k]
  rw [rdist]
  linarith only [e,f,gap_triangle x y u,gap_triangle u w x]

private theorem rank_proxy [LiftResults] (lift : IsGLift p.Λ H) (fine : Focus p)
    (hc : 0 < p.c) (s : Tariff g n z)
    {y f} (hy : IsSpike p y) (hf : Proxy g n y f) :
    rdist (level g n H y z) (level g n H f z) ≤ fee g n ∧
    rk (level g n H f z) ≤ (2*exp (-(z-1))+1) * (tailBase g n / T g n) := by
  have tp := pos_tol n
  have qp := div_pos (pos_base g n) (T_pos' g n)
  have lo := (fine.proxy_ray lift hy.range.l2 hf (show z-tolerance n + _ ≤ z by simp)).2
  constructor
  · have hi := (fine.proxy_ray lift hy.range.l2 hf (a := z) le_rfl).1
    have anti : Antitone (level g n H y) :=
      fun _ _ h => Score.ge_antitone _ (high_mono h)
    apply le_trans (sandwich (anti (le_add_of_nonneg_right tp.le))
      (anti (sub_le_self _ tp.le)))
    rw [rank_exact lift hc hy, rank_exact lift hc hy]
    apply (add_le_add (add_le_add (tail_band s) (hi.trans s.burr)) (lo.trans s.burr)).trans
    apply le_trans _ s.pay
    rw [← add_mul, ← add_mul]
    gcongr
    nlinarith [exp_pos (-(z-1))]
  · apply (sub_le_iff_le_add.mp ((sub_rk_le_gap ..).trans (lo.trans s.burr))).trans
    rw [rank_exact lift hc hy, add_mul, add_comm]
    exact add_le_add (tail_lo s) (mul_le_mul_of_nonneg_right
      (s.tiny.trans (by norm_num)) qp.le)

/-- Deterministic arithmetic for budgeting. -/
private theorem balance (s : Tariff g n z) {r c : ℝ}
    (nn : 0 ≤ r) (hr : r ≤ (2*exp (-(z-1))+1) * (tailBase g n / T g n))
    (bill : c * ((T g n : ℝ)^2 + z) ≤
      (T g n : ℝ)^2 * r + 2*(tailBase g n / T g n)) :
    tolerance n * r ≤ fee g n ∧ c * (1+tolerance n) ≤ r + fee g n := by
  let e := tolerance n
  let C := exp (-(z-1))
  let u := tailBase g n / T g n
  let t := (T g n : ℝ)^2
  have tp : 0 < t := pow_pos (T_pos' ..) _
  have up : 0 < u := div_pos (pos_base ..) (T_pos' ..)
  have ep : 0 < e := pos_tol _
  have cp : 0 < C := exp_pos _
  have zp : 0 < t+z := lt_of_lt_of_le (by positivity) s.range.1
  constructor
  · calc
      e * r ≤ e * ((8*C+12)*u) := by
        apply mul_le_mul_of_nonneg_left _ ep.le
        exact hr.trans (mul_le_mul_of_nonneg_right (show 2*C+1 ≤ _ by linarith) up.le)
      _ = (8*C+12)*e*u := by ring
      _ ≤ _ := s.pay
  have k : e*t-z ≤ 2*e*t := by linarith only [s.ample, neg_abs_le z]
  have m : 2*(1+e) ≤ 4*e*t := by linarith only [s.ample, s.tiny, abs_nonneg z]
  rw [← sub_le_iff_le_add', ← mul_le_mul_iff_left₀ zp]
  calc
    (c*(1+e)-r)*(t+z)
        ≤ (e*t-z)*r + 2*(1+e)*u := by
          rw [sub_mul, mul_right_comm c]
          apply (sub_le_sub_right (mul_le_mul_of_nonneg_right bill (by positivity)) _).trans
          exact le_of_eq (by unfold e t u; ring)
    _ ≤ (2*e*t)*((2*C+1)*u) + 4*e*t*u :=
      add_le_add (mul_le_mul k hr nn (by positivity)) (mul_le_mul_of_nonneg_right m up.le)
    _ = (8*C+12)*e*u * (t/2) := by ring
    _ ≤ fee g n * (t+z) :=
      mul_le_mul_of_nonneg s.pay (by linarith only [s.range.1])
        (show 0 ≤ (8*C+12)*e*u by positivity) (by positivity)

public theorem billing [LiftResults] (lift : IsGLift p.Λ H) (fine : Focus p)
    (hc : 0 < p.c) (s : Tariff g n z) {y f} (hy : IsSpike p y) (hf : Proxy g n y f) :
    rdist (level g n H y z) (level g n H f z) ≤ fee g n ∧
    tolerance n * rk (level g n H f z) ≤ fee g n ∧
    ∀ {h : S → EReal} {M : ℝ} (_ : 0 < M),
      Budgeted H h p.Λ f (p.m * M * (1 + tolerance n)) →
        h (level g n H f z) ≤ ↑(M * (rk (level g n H f z) + fee g n)) := by
  obtain ⟨close,small⟩ := rank_proxy lift fine hc s hy hf
  obtain ⟨k,m⟩ := balance s (rk_nonneg _) small
    (rank_bill lift hc hf.1 (lt_of_lt_of_le (by positivity) s.range.1))
  refine ⟨close,k,?_⟩
  intro h M pos up
  apply (up (high g n z)).trans
  apply EReal.coe_le_coe_iff.mpr
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left m pos.le)

end OAI.NumberTheory.Langlands.Search.Upper
