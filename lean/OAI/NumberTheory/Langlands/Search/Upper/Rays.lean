module

public import OAI.NumberTheory.Langlands.Search.Upper.Economy
public import OAI.NumberTheory.Langlands.Search.LiftApi
import OAI.NumberTheory.Langlands.Search.Cov
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.GapIntegral

/-!
# Pointwise Gaussian estimates for a single spike

* `Focus`: blur estimate, for scores close enough in L².
* `Zoom`: prediction at the spike.
* Rounding a near translate to the spike.

We use just an exponential moment bound, in particular the "tilted"
version with one variable already high.
-/

namespace OAI.NumberTheory.Langlands.Search.Upper
open Real _root_.MeasureTheory Filter GSpace.Var

variable {I : Type} (d : Setup I) {g n : ℕ}
variable {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice S] [Ranked S] [CutOK S]
variable {p : Cfg g n} {H : Score L → Score S}

private theorem joint [LiftResults] (lift : IsGLift p.Λ H)
    {f k} (hf : Score.L2 f) (hk : Score.L2 k) :
    ∃ (G : GSpace ((H f).pairLaw (H k))) (X Y : G.Var),
      (∀ ω, X ω = ω.1) ∧ (∀ ω, Y ω = ω.2) ∧
      X.cov X = f.pair f / (den L * p.Λ^2) ∧
      Y.cov Y = k.pair k / (den L * p.Λ^2) ∧
      X.cov Y = f.pair k / (den L * p.Λ^2) := by
  obtain ⟨G, fst, snd⟩ := lift.props.pair_joint hf hk
  refine ⟨G, G.mkVar _ fst, G.mkVar _ snd, fun _ => rfl, fun _ => rfl,
    ?_, ?_, lift.pair hf hk⟩
  · have h := (H f).realizes_fst (H k)
    rw [← lift.pair hf hf, h.pair h, Score.law_pairGrid]
    rfl
  · have h := (H f).realizes_snd (H k)
    rw [← lift.pair hk hk, h.pair h, Score.law_pairGrid]
    rfl

/-- Tilt coefficient in lift units. -/
@[expose] public noncomputable def ray (g n : ℕ) :=
  (T g n : ℝ)^2 * ((g + 3 : ℝ) / 2)

public theorem ray_pos (g n : ℕ) : 0 < ray g n := by
  have := T_pos' g n
  unfold ray
  positivity

public theorem ray_height (g n : ℕ) (z : ℝ) :
    ray g n * high g n z = (T g n : ℝ)^2 + z := by
  have := T_pos' g n
  unfold ray high
  field_simp

public theorem degRay :
    d.Deg (fun w => ray d.g (d.n w.2)) (200*(d.g+1:ℝ)) :=
  ((d.degT.pow 2).mul (d.degConst (by positivity))).adjust (by push_cast; ring)

public theorem ray_eq (hc : 0 < p.c) :
    ray g n = p.Λ^2 / p.m := by
  have := p.m_pos hc
  rw [Cfg.Λ, div_pow, p.σ_sq hc, ray]
  field_simp

private theorem ray_sq (hc : 0 < p.c) {D : ℝ} (hp : 0 < D) :
    ray g n ^ 2 * (D * p.σ^2 / (D * p.Λ^2)) = (T g n : ℝ)^2 := by
  have := p.m_pos hc
  have := p.Λ_pos hc
  calc
    _ = ray g n * (p.σ^2 / p.m) := by rw [ray_eq hc]; field_simp
    _ = _ := by rw [ray, p.σ_sq hc]; field_simp

/-! ### Blur -/

public structure Focus (p : Cfg g n) : Prop where
  gain : 2 * (T g n : ℝ) ≤ p.Λ^2
  room : tailBase g n ^ 2 ≤ burr g n
  blur : 1 / (T g n : ℝ)^3 ≤ tolerance n
  blur_ray : ray g n / (T g n : ℝ)^3 ≤ tolerance n

public theorem focus : ∀ᶠ w in d.W.f, Focus (d.cfg w) := by
  filter_upwards [
    (d.degTwo.mul d.degT).le (d.degΛ.pow 2) (by push_cast; linarith),
    base_sq_le_burr d,
    (d.degOne.div (d.degT.pow 3)).le (degTol d) (by push_cast; linarith),
    ((degRay d).div (d.degT.pow 3)).le (degTol d) (by push_cast; linarith)]
    with _ h₁ h₂ h₃ h₄ using ⟨h₁,h₂,h₃,h₄⟩

namespace Focus

public theorem close [LiftResults] (fine : Focus p) (lift : IsGLift p.Λ H)
    {f k} (hf : Score.L2 f) (hk : Score.L2 k) {δ} (hp : 0 < δ)
    (hd : (f.d2 k)^2 ≤ den L * (δ^2 / T g n))
    {a b : ℝ} (h : a + δ ≤ b) :
    gap ((H f).ge b) ((H k).ge a) ≤ burr g n := by
  have ht := T_pos' g n
  obtain ⟨G,X,Y,ex,ey,xx,yy,xy⟩ := joint lift hf hk
  rw [← Score.pairLaw_gap]
  calc
    _ ≤ ((H f).pairLaw (H k)).real {ω | δ ≤ (X-Y) ω} := by
      refine measureReal_mono ?_
      rintro ω ⟨h₁ : b ≤ ω.1, h₂ : ω.2 < a⟩
      change δ ≤ X ω - Y ω
      rw [ex,ey]
      linarith only [h₁,h₂,h]
    _ ≤ exp (-(δ^2) / (2 * (δ^2 / (2 * (T g n : ℝ)^2)))) := by
      apply tail_le _ hp.le (by positivity)
      have := lift.den_pos
      calc
        _ = (f.d2 k)^2 / (den L * p.Λ^2) := by
          rw [cov_sub_left, cov_sub_right, cov_sub_right, cov_comm Y X, xx, yy, xy,
            Score.d2_sq hf hk]
          ring
        _ ≤ (den L * (δ^2 / T g n)) / (den L * (2 * T g n)) := by
          gcongr
          exact fine.gain
        _ = _ := by field_simp
    _ = tailBase g n ^ 2 := by
      rw [tailBase, sq (exp _), ← exp_add]
      congr 1
      field_simp
      ring
    _ ≤ _ := fine.room

public theorem proxy [LiftResults] (fine : Focus p) (lift : IsGLift p.Λ H)
    {f k} (hf : Score.L2 f) (hk : Proxy g n f k)
    {a b : ℝ} (h : a + 1 / (T g n : ℝ)^3 ≤ b) :
    gap ((H f).ge b) ((H k).ge a) ≤ burr g n ∧
    gap ((H k).ge b) ((H f).ge a) ≤ burr g n := by
  have ht : (1 : ℝ) ≤ T g n := by exact_mod_cast T_pos g n
  have hd : (f.d2 k)^2 ≤ den L * ((1 / (T g n : ℝ)^3)^2 / T g n) := by
    refine hk.2.trans (mul_le_mul_of_nonneg_left ?_ lift.den_pos.le)
    field_simp
    exact one_le_pow₀ ht
  refine ⟨fine.close lift hf hk.1 (by positivity) hd h,
    fine.close lift hk.1 hf (by positivity) ?_ h⟩
  rwa [Score.d2_comm]

public theorem proxy_ray [LiftResults] (fine : Focus p) (lift : IsGLift p.Λ H)
    {f k} (hf : Score.L2 f) (hk : Proxy g n f k)
    {a b : ℝ} (h : a + tolerance n ≤ b) :
    gap (level g n H f b) (level g n H k a) ≤ burr g n ∧
    gap (level g n H k b) (level g n H f a) ≤ burr g n := by
  apply fine.proxy lift hf hk
  rw [← mul_le_mul_iff_right₀ (ray_pos g n), mul_add, ray_height, ray_height,
    ← mul_div_assoc, mul_one]
  linarith only [h, fine.blur_ray]

end Focus

/-! ### Tilted estimates -/

private theorem two_rays {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {G : GSpace μ}
    (A D : G.Var) (s : Set Ω)
    (ha : A.cov A = (T g n : ℝ)^2)
    {δ} (hp : 0 < δ) (hd : 8*(B n : ℝ)^2 * D.cov D ≤ δ^2)
    (h : ∀ ω ∈ s, (T g n : ℝ)^2 - 2*(B n : ℝ)^2 ≤ A ω ∧ D.cov A + δ ≤ D ω) :
    μ.real s ≤ burr g n := by
  let t := 8*(B n : ℝ)^2 / δ
  have t0 : 0 ≤ t := by unfold t; positivity
  refine ((A + t • D).prob_le s (_ + t*(D.cov A + δ))
    (fun ω hw => add_le_add (h ω hw).1
      (mul_le_mul_of_nonneg_left (h ω hw).2 t0))).trans ?_
  rw [burr, tailBase, ← exp_add, exp_le_exp]
  rw [cov_add_left, cov_add_right, cov_add_right, ha, cov_smul_self,
    cov_smul_left, cov_smul_right, cov_comm A D]
  have c : t * δ = 8*(B n : ℝ)^2 := div_mul_cancel₀ _ hp.ne'
  have b : t * D.cov D ≤ δ := by
    unfold t
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    simpa only [sq] using hd
  linarith only [c, mul_le_mul_of_nonneg_left b t0]

public theorem ranged_sq {f : Score L} {R} (hf : f.InRange (-R) R) :
    f.pair f ≤ den L * R^2 := by
  let rf := f.realizes
  rw [rf.pair rf]
  calc
    _ ≤ ∫ _ : ℝ, R^2 ∂f.grid.law := by
      simp only [← sq]
      apply integral_mono_ae (rf.integrable_sq hf.l2) (integrable_const _)
      filter_upwards [(rf.inRange_iff ..).mp hf] with x hx
      exact sq_le_sq' hx.1 hx.2
    _ = _ := by rw [integral_const, f.grid.total]; rfl

public theorem predict_bounds (hc : 0 < p.c) (hp : 0 < den L)
    {y f : Score L} (hy : IsSpike p y) {a b} (hf : Score.InRange f a b) :
    a ≤ predict p f y ∧ predict p f y ≤ b := by
  have dp := mul_pos hp (p.m_pos hc)
  have rf := f.realizes_fst y
  have ry := f.realizes_snd y
  have pi := rf.integrable_mul ry hf.l2 hy.range.l2
  have yi := ry.integrable hy.range.l2.l1
  rw [predict, div_div, le_div_iff₀ dp, div_le_iff₀ dp,
    ← hy.mean, ry.mean, ← integral_const_mul, ← integral_const_mul, rf.pair ry]
  constructor
  · refine integral_mono_ae (yi.const_mul a) pi ?_
    filter_upwards [(rf.inRange_iff ..).mp hf, (ry.inRange_iff ..).mp hy.range] with x xf xy
    exact mul_le_mul_of_nonneg_right xf.1 xy.1
  · refine integral_mono_ae pi (yi.const_mul b) ?_
    filter_upwards [(rf.inRange_iff ..).mp hf, (ry.inRange_iff ..).mp hy.range] with x xf xy
    exact mul_le_mul_of_nonneg_right xf.2 xy.1

public structure Zoom (p : Cfg g n) (z R : ℝ) : Prop where
  pos : 0 < p.c
  coord : -(2*(B n : ℝ)^2) ≤ z
  var : 8*(B n : ℝ)^2 * (R^2 / p.Λ^2) ≤ tolerance n ^ 2

private theorem coord (z : ℝ) : ∀ᶠ w in d.W.f, -(2*(B (d.n w.2) : ℝ)^2) ≤ z := by
  filter_upwards [d.B_top.eventually (eventually_ge_atTop (1-z))] with w hw
  nlinarith

public theorem zoom (z : ℝ) {R : ℝ} (hp : 0 < R) :
    ∀ᶠ w in d.W.f, Zoom (d.cfg w) z R := by
  filter_upwards [coord d z,
    (((d.degConst (by norm_num : (0:ℝ)<8)).mul (d.degB.pow 2)).mul
      (((d.degConst hp).pow 2).div (d.degΛ.pow 2))).le
      ((degTol d).pow 2) (by push_cast; linarith)]
    with w c v using ⟨d.c_pos,c,v⟩

/-- On one high spike level, errors of prediction larger than the
tolerance occur only on a negligible rank. -/
public theorem Zoom.prediction [LiftResults] (lift : IsGLift p.Λ H)
    {z R} (zoom : Zoom p z R) {y f} (hy : IsSpike p y) (hf : Score.InRange f (-R) R) :
    gap (level g n H y z) ((H f).ge (predict p f y - tolerance n)) ≤ burr g n ∧
    rk (level g n H y z ⊓ (H f).ge (predict p f y + tolerance n)) ≤ burr g n := by
  obtain ⟨G,X,Y,ex,ey,xx,yy,xy⟩ := joint lift hy.range.l2 hf.l2
  have dp := lift.den_pos
  have lp := lift.pos
  let A := ray g n • X
  have ha : A.cov A = (T g n : ℝ)^2 := by
    rw [cov_smul_self, xx, hy.sq, ray_sq zoom.pos dp]
  have hp : Y.cov A = predict p f y := by
    rw [cov_smul_right, cov_comm, xy, Score.pair_comm, predict, ray_eq zoom.pos]
    have := p.m_pos zoom.pos
    field_simp
  have hd : 8*(B n : ℝ)^2 * Y.cov Y ≤ tolerance n ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans zoom.var
    rw [yy, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀' dp).mpr (ranged_sq hf)) (sq_nonneg _)
  have level_hi (ω : ℝ × ℝ) (h : high g n z ≤ ω.1) :
      (T g n : ℝ)^2 - 2*(B n : ℝ)^2 ≤ A ω := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (h.trans_eq (ex ω).symm) (ray_pos g n).le)
    rw [ray_height]
    exact add_le_add le_rfl zoom.coord
  constructor
  · rw [level, ← Score.pairLaw_gap]
    refine two_rays A (-Y) _ ha (pos_tol _) (by simpa) ?_
    rintro ω ⟨h₁,h₂ : ω.2 < _⟩
    refine ⟨level_hi ω h₁, ?_⟩
    rw [cov_neg_left, hp, GSpace.Var.neg_apply, ey]
    linarith only [h₂]
  · rw [level, ← Score.pairLaw_real_Ici_prod_Ici]
    refine two_rays A Y _ ha (pos_tol _) hd ?_
    rintro ω ⟨h₁,h₂⟩
    refine ⟨level_hi ω h₁, ?_⟩
    rw [hp, ey]
    exact h₂

/-! ### Rounding near translates -/

public structure Angle (p : Cfg g n) (a b : ℝ) : Prop where
  pos : 0 < p.c
  coord : -(2*(B n : ℝ)^2) ≤ b
  sep : a < b
  skew : 1 / (B n : ℝ)^3 ≤ (b-a)/2
  slack : 16 / (B n : ℝ) ≤ ((b-a)/2)^2

public theorem angle {a b : ℝ} (h : a < b) :
    ∀ᶠ w in d.W.f, Angle (d.cfg w) a b := by
  have hp : 0 < (b-a)/2 := half_pos (sub_pos.mpr h)
  filter_upwards [coord d b,
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp d.B_top).eventually
      (eventually_ge_atTop (1 / ((b-a)/2))),
    d.B_top.eventually (eventually_ge_atTop (16 / ((b-a)/2)^2))] with w c k s
  exact ⟨d.c_pos,c,h,
    (div_le_iff₀' (pow_pos (B_pos' _) _)).mpr ((div_le_iff₀ hp).mp k),
    (div_le_iff₀' (B_pos' _)).mpr ((div_le_iff₀ (sq_pos_of_pos hp)).mp s)⟩

public theorem Angle.near [LiftResults] (lift : IsGLift p.Λ H)
    {a b} (angle : Angle p a b) {y f} (hy : IsSpike p y) (hf : Near p f y) :
    gap (level g n H f b) (level g n H y a) ≤ burr g n := by
  obtain ⟨G,X,Y,ex,ey,xx,yy,xy⟩ := joint lift hf.range.l2 hy.range.l2
  let A := ray g n • X
  let C := ray g n • Y
  have aa : A.cov A = (T g n : ℝ)^2 := by
    rw [cov_smul_self, xx, hf.sq, ray_sq angle.pos lift.den_pos]
  have cc : C.cov C = (T g n : ℝ)^2 := by
    rw [cov_smul_self, yy, hy.sq, ray_sq angle.pos lift.den_pos]
  have ht := T_pos' g n
  have hb := B_pos' n
  have ac : (T g n : ℝ)^2 - 1 / (B n : ℝ)^3 ≤ A.cov C := by
    let t := 1 - 1 / ((B n : ℝ)^3 * (T g n : ℝ)^2)
    rw [cov_smul_left, cov_smul_right, ← mul_assoc, ← sq, xy]
    calc
      _ = (T g n : ℝ)^2 * t := by unfold t; field_simp
      _ = (ray g n)^2 * (den L * p.σ^2 * t / (den L * p.Λ^2)) := by
        rw [← div_mul_eq_mul_div, ← mul_assoc, ray_sq angle.pos lift.den_pos]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hf.pair (mul_nonneg lift.den_pos.le (sq_nonneg _)))
        (sq_nonneg _)
  rw [level, level, ← Score.pairLaw_gap]
  refine two_rays A (A-C) _ aa (half_pos (sub_pos.mpr angle.sep)) ?_ ?_
  · apply le_trans _ angle.slack
    calc
      _ ≤ 8*(B n : ℝ)^2 * (2 * (1 / (B n : ℝ)^3)) := by
        gcongr
        rw [cov_sub_left, cov_sub_right, cov_sub_right, aa, cc, cov_comm C A]
        linarith only [ac]
      _ = _ := by field_simp; ring
  · rintro ω ⟨h₁ : _ ≤ ω.1,h₂ : ω.2 < _⟩
    have left : (T g n : ℝ)^2 + b ≤ A ω := by
      rw [← ray_height]
      exact mul_le_mul_of_nonneg_left (h₁.trans_eq (ex ω).symm) (ray_pos g n).le
    have right : C ω ≤ (T g n : ℝ)^2 + a := by
      rw [← ray_height]
      exact mul_le_mul_of_nonneg_left ((ey ω).trans_le h₂.le) (ray_pos g n).le
    refine ⟨(add_le_add le_rfl angle.coord).trans left, ?_⟩
    rw [cov_sub_left, aa, cov_comm C A, GSpace.Var.sub_apply]
    linarith only [left,right,ac,angle.skew]

end OAI.NumberTheory.Langlands.Search.Upper
