module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaAnalytic
import Mathlib.Analysis.Complex.AbsMax

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Theta

open Exponential.Siegel Filter Matrix Topology
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {τ : Mat g}

/-! ## Preliminaries on periods and torsion -/

abbrev Vec (g : ℕ) := Fin g → ℂ
abbrev Coord (g : ℕ) := Idx g → ℝ
abbrev Rational (g : ℕ) := Idx g → ℚ
abbrev Integral (g : ℕ) := Idx g → ℤ

def rat : Rational g →+ Coord g where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

lemma rat_apply (x : Rational g) (i) : rat x i = x i := rfl

def tors (τ : Mat g) : Rational g →+ Vec g := (WReal τ).toAddMonoidHom.comp rat

lemma tors_def (τ : Mat g) (x : Rational g) : tors τ x = WReal τ (rat x) := rfl

def int : Integral g →+ Coord g where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

lemma int_apply (x : Integral g) (i) : int x i = x i := rfl

def per (τ : Mat g) : Integral g →+ Vec g := (WReal τ).toAddMonoidHom.comp int

lemma per_def (τ : Mat g) (x : Integral g) : per τ x = WReal τ (int x) := rfl

lemma WReal_split (τ : Mat g) (x : Coord g) :
    WReal τ x = τ *ᵥ (fun i => (x (.inl i) : ℂ)) + (fun i => (x (.inr i) : ℂ)) := by
  change fromCols τ 1 *ᵥ (Complex.ofReal ∘ x) = _
  rw [fromCols_mulVec, one_mulVec]
  rfl

lemma tors_eq (τ : Mat g) (x : Rational g) :
    tors τ x = W τ *ᵥ (fun i => (x i : ℂ)) := by
  change W τ *ᵥ (Complex.ofReal ∘ rat x) = _
  simp [Function.comp_def, rat_apply]

lemma tors_split (τ : Mat g) (x : Rational g) :
    tors τ x = τ *ᵥ (fun i => (x (.inl i) : ℂ)) + (fun i => (x (.inr i) : ℂ)) := by
  simp [tors_def, WReal_split, rat_apply]

lemma per_eq (τ : Mat g) (x : Integral g) :
    per τ x = W τ *ᵥ (fun i => (x i : ℂ)) := by
  change W τ *ᵥ (Complex.ofReal ∘ int x) = _
  simp [Function.comp_def, int_apply]

lemma per_split (τ : Mat g) (x : Integral g) :
    per τ x = τ *ᵥ (fun i => (x (.inl i) : ℂ)) + (fun i => (x (.inr i) : ℂ)) := by
  simp [per_def, WReal_split, int_apply]

lemma WReal_continuous :
    Continuous (fun p : Mat g × Coord g => WReal p.1 p.2) := by
  simp_rw [WReal_split]
  fun_prop

lemma dense_rat : DenseRange (rat (g := g)) :=
  DenseRange.piMap (f := fun _ => Rat.cast) (fun _ => Rat.denseRange_cast)

lemma dense_tors (h : IsSiegel τ) : DenseRange (tors τ) :=
  h.WEquiv.surjective.denseRange.comp dense_rat h.WEquiv.continuous

lemma dense_add_tors (h : IsSiegel τ) (z) : DenseRange (fun x => z + tors τ x) :=
  (Homeomorph.addLeft z).surjective.denseRange.comp (dense_tors h) (Homeomorph.addLeft z).continuous

def char (x : Rational g) : TChar g := (x ∘ Sum.inl, x ∘ Sum.inr)

lemma proportional_of_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f k : E → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) (hk : ∀ z, AnalyticAt ℂ k z)
    {r : ℝ} (h : ∀ z, ‖f z‖ = r * ‖k z‖) {z₀ : E} (hne : k z₀ ≠ 0) :
    ∀ z, f z = f z₀ / k z₀ * k z := by
  let t := fun z => f z / k z
  have hn z (hz : k z ≠ 0) : ‖t z‖ = r := by
    rw [norm_div, h, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)]
  have he := (hk z₀).continuousAt.eventually_ne hne
  have ht : ∀ᶠ z in 𝓝 z₀, t z = t z₀ := Complex.eventually_eq_of_isLocalMax_norm
    (he.mono fun z hz => ((hf z).fun_div (hk z) hz).differentiableAt)
    (he.mono fun z hz => ((hn z hz).trans (hn z₀ hne).symm).le)
  have e : f = fun z => t z₀ * k z := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf z)
    (fun z _ => analyticAt_const.fun_mul (hk z)) ((he.and ht).mono fun z hz => (div_eq_iff hz.1).mp hz.2)
  exact congrFun e

/-! ## Separation

Strategy: write the difference as `WReal τ v` and compare theta functions
with characteristics v and zero.

* If their norms are proportional, so are the entire functions themselves;
  automorphy then implies v integral.
* The norm proportionality at torsion-translates follows by the shift
  identities from our assumption of proportional absolute coordinates.
  Then use density.
-/

section Separate

open Complex (I)
open scoped Real

private abbrev l (v : Coord g) : Vec g := Complex.ofReal ∘ (v ∘ Sum.inl)
private abbrev rgt (v : Coord g) : Vec g := Complex.ofReal ∘ (v ∘ Sum.inr)
private def tr (τ : Mat g) (v : Coord g) : Vec g → ℂ := θ (l v) (rgt v) τ

private lemma an_tr (h : IsSiegel τ) (v : Coord g) (z) : AnalyticAt ℂ (tr τ v) z :=
  analyticAt_θ analyticAt_const analyticAt_const analyticAt_const analyticAt_id h

private lemma tr_rat (τ : Mat g) (x : Rational g) :
    tr τ (rat x) = θχ (char x) τ := by
  funext z
  simp [tr, θχ, char, l, rgt, Function.comp_def, rat_apply]

private lemma tr_shift (h : IsSiegel τ) (v w : Coord g) (z) :
    ‖tr τ (v + w) z‖ = ‖θexp τ z (l w)‖ * ‖tr τ v (z + WReal τ w)‖ := by
  unfold tr
  have hl : l (v + w) = l v + l w := by ext; simp [l]
  have hb : rgt (v + w) = rgt v + rgt w := by ext; simp [rgt]
  rw [hl, hb, θ_shift h.1, norm_mul, WReal_split]
  rw [norm_θexp_real, norm_θexp_real, ← hb]
  have him : Complex.im ∘ (z + rgt (v + w)) = Complex.im ∘ z := by ext; simp [rgt]
  rw [him]
  rfl

private lemma integer_of_phase {x : ℝ}
    (h : Complex.exp (2 * π * I * x) = 1) : ∃ n : ℤ, x = n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  rw [mul_comm] at hn
  have e : (x : ℂ) = n := mul_right_cancel₀ (by simp [Real.pi_ne_zero]) hn
  exact ⟨n, by exact_mod_cast e⟩

private lemma char_integral (h : IsSiegel τ) (a rgt' : Vec g) (c : ℂ)
    (he : ∀ z, θ a rgt' τ z = c * θ 0 0 τ z) {z} (hz : θ a rgt' τ z ≠ 0)
    (s t : Fin g → ℤ) :
    Complex.exp (2 * π * I * (a ⬝ᵥ (fun i => (t i : ℂ)))) =
      Complex.exp (2 * π * I * ((fun i => (s i : ℂ)) ⬝ᵥ rgt')) := by
  apply mul_right_cancel₀ hz
  conv_lhs =>
    rw [← θ_shift_int _ _ _ _ s t, θ_shift h.1, he]
  have cst := θ_shift_int τ 0 0 z s t
  rw [θ_shift h.1, zero_dotProduct, mul_zero, Complex.exp_zero, one_mul, zero_add] at cst
  let tc := fun i => (t i : ℂ)
  rw [he z, ← cst, show z + (rgt' + tc) = z + tc + rgt' by abel, θexp_add_z]
  ring

private lemma tr_nonzero (h : IsSiegel τ) (v : Coord g) : ∃ z, tr τ v z ≠ 0 := by
  obtain ⟨t, ht⟩ := h.exists_theta_nonzero_left (l v) 0
  exact ⟨(fun i => (t i : ℂ)) - rgt v, by simpa [tr, θ, θterm] using ht⟩

private lemma tr_integral (h : IsSiegel τ) (v : Coord g) {r : ℝ}
    (he : ∀ z, ‖tr τ v z‖ = r * ‖tr τ 0 z‖) : ∃ n : Integral g, v = int n := by
  obtain ⟨z, hz⟩ := tr_nonzero h 0
  have e := proportional_of_norm (an_tr h v) (an_tr h 0) he hz
  obtain ⟨w, hw⟩ := tr_nonzero h v
  have e0 : tr τ 0 = θ 0 0 τ := by
    rw [tr, show l (g := g) 0 = 0 by ext; simp [l], show rgt (g := g) 0 = 0 by ext; simp [rgt]]
  rw [e0] at e
  have ci := char_integral h (l v) (rgt v) _ e hw
  suffices ∀ i, ∃ n : ℤ, v i = n by
    choose n hn using this
    exact ⟨n, funext hn⟩
  intro i
  apply integer_of_phase
  cases i with
  | inl i => simpa [l, dotProduct, Pi.single_apply] using ci 0 (Pi.single i 1)
  | inr i => simpa [rgt, dotProduct, Pi.single_apply] using (ci (Pi.single i 1) 0).symm

/-- Absolute theta values up to simultaneous proportionality separate
points modulo periods. -/
theorem separates (h : IsSiegel τ) {z w : Vec g} {r : ℝ}
    (he : ∀ a, ‖θχ a τ w‖ = r * ‖θχ a τ z‖) : w - z ∈ (per τ).range := by
  obtain ⟨v, hv⟩ := h.WReal_bijective.2 (w - z)
  suffices ∃ n : Integral g, v = int n by
    obtain ⟨n, rfl⟩ := this
    exact ⟨n, hv⟩
  refine tr_integral h v (r := ‖θexp τ z (l v)‖ * r) (fun y => ?_)
  induction y using (dense_add_tors h z).induction_on with
  | hp =>
    have ct u := continuous_iff_continuousAt.mpr fun x => (an_tr h u x).continuousAt
    exact isClosed_eq (ct v).norm (continuous_const.mul (ct 0).norm)
  | ih x =>
    rw [tors_def]
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr (θexp_ne_zero τ z (l (rat x))))
    conv_rhs =>
      rw [mul_left_comm, ← tr_shift h, zero_add, tr_rat]
    rw [← tr_shift h, add_comm v, tr_shift h, hv, add_sub_cancel, tr_rat, he, mul_assoc]

end Separate

/-! ## Absolute ratios -/

/-- Squared absolute theta ratio. -/
def R (a b : TChar g) (τ : Mat g) (z : Vec g) : ℝ := ‖θχ a τ z / θχ b τ z‖ ^ 2

variable {a b : TChar g} {z w : Vec g}

lemma separates_R (h : IsSiegel τ) (hw : θχ b τ w ≠ 0)
    (he : ∀ a, R a b τ z = R a b τ w) : w - z ∈ (per τ).range := by
  refine separates h (r := ‖θχ b τ w‖ / ‖θχ b τ z‖) fun a => ?_
  have eq := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (he a)
  rw [norm_div, norm_div] at eq
  rw [div_mul_eq_mul_div, mul_div_assoc, eq, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw)]

lemma analytic_sq (z : ℂ) : AnalyticAt ℝ (fun w : ℂ => ‖w‖ ^ 2) z := by
  simp_rw [Complex.sq_norm, Complex.normSq_apply]
  have hr := Complex.reCLM.analyticAt z
  have hi := Complex.imCLM.analyticAt z
  exact (hr.fun_mul hr).fun_add (hi.fun_mul hi)

lemma analytic_R (h : IsSiegel τ) (a) (hb : θχ b τ z ≠ 0) :
    AnalyticAt ℝ (R a b τ) z :=
  (analytic_sq _).comp (((h.analyticAt_θχ_z a z).fun_div (h.analyticAt_θχ_z b z) hb).restrictScalars)

lemma analytic_R_uncurry (h : IsSiegel τ) (a) (hb : θχ b τ z ≠ 0) :
    AnalyticAt ℝ (Function.uncurry (R a b)) (τ, z) :=
  (analytic_sq _).comp
    (((h.analyticAt_θχ_uncurry a z).fun_div (h.analyticAt_θχ_uncurry b z) hb).restrictScalars)

lemma fderiv_R_zero (ha : θχ a τ z = 0) : fderiv ℝ (R a b τ) z = 0 :=
  IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => by
    change R a b τ z ≤ R a b τ y
    rw [show R a b τ z = 0 by simp [R, ha]]
    exact sq_nonneg _)

def charFactor (x : Rational g) (a : TChar g) : ℂ :=
  phase (-((char x).1 ⬝ᵥ (a.2 + (char x).2)))

lemma charFactor_mem (x : Rational g) (a) : charFactor x a ∈ qbar := phase_mem _
lemma norm_charFactor (x : Rational g) (a) : ‖charFactor x a‖ = 1 := phase_norm _

def torsFactor (τ : Mat g) (x : Rational g) (z : Vec g) : ℂ :=
  (θexp τ z (fun i => (x (.inl i) : ℂ)))⁻¹

lemma torsFactor_ne (τ : Mat g) (x z) : torsFactor τ x z ≠ 0 :=
  inv_ne_zero (θexp_ne_zero _ _ _)

lemma θχ_add_tors (h : IsSiegel τ) (a x z) :
    θχ a τ (z + tors τ x) =
      torsFactor τ x z * (charFactor x a * θχ (a + char x) τ z) := by
  rw [tors_split, ← mul_assoc]
  exact θχ_translate h.1 a (char x).1 (char x).2 z

lemma R_add_tors (h : IsSiegel τ) (a b x z) :
    R a b τ (z + tors τ x) = R (a + char x) (b + char x) τ z := by
  rw [R, R, θχ_add_tors h, θχ_add_tors h, mul_div_mul_left _ _ (torsFactor_ne _ _ _)]
  simp [norm_charFactor]

lemma per_discrete (h : IsSiegel τ) : ∀ᶠ z in 𝓝 (0 : Vec g), z ∈ (per τ).range → z = 0 := by
  have : ‖h.WEquiv.symm 0‖ < 1 := by simp
  filter_upwards [h.WEquiv.symm.continuous.norm.continuousAt.eventually
    (gt_mem_nhds this)] with z hz hz'
  obtain ⟨n, rfl⟩ := hz'
  change ‖h.WEquiv.symm (h.WEquiv (int n))‖ < 1 at hz
  rw [h.WEquiv.symm_apply_apply] at hz
  suffices n = 0 by simp [this]
  funext i
  apply Int.abs_lt_one_iff.mp
  have : |(n i : ℝ)| < 1 := lt_of_le_of_lt (norm_le_pi_norm (int n) i) hz
  exact_mod_cast this

/-- The squared absolute ratios detect real tangent vectors.

Via the rational shift identity, a vector killed here is killed on a dense
set, hence everywhere (wherever denominator is nonzero). Integrate in
a short interval along that direction; apply separation and discreteness. -/
theorem immersion (h : IsSiegel τ) (z v : Vec g)
    (hz : ∀ a b, θχ b τ z ≠ 0 → fderiv ℝ (R a b τ) z v = 0) : v = 0 := by
  have van (a b w) (hw : θχ b τ w ≠ 0) : fderiv ℝ (R a b τ) w v = 0 := by
    by_contra hn
    obtain ⟨_, ⟨x, rfl⟩, h₁, h₂⟩ := ((mem_closure_iff_frequently.mp (dense_add_tors h z w)).and_eventually
      (((h.analyticAt_θχ_z b w).continuousAt.eventually_ne hw).and
      (((analytic_R h a hw).fderiv.continuousAt.clm_apply continuousAt_const).eventually_ne hn))).exists
    apply h₂
    rw [← fderiv_comp_add_right, funext (R_add_tors h a b x)]
    exact hz _ _ fun e => h₁ (by rw [θχ_add_tors h, e, mul_zero, mul_zero])
  obtain ⟨b, hb⟩ := h.exists_theta_nonzero 0
  let f (t : ℝ) := t • v
  have hf (t) : HasDerivAt f v t := by simpa using (hasDerivAt_id t).smul_const v
  have h0 : f 0 = 0 := zero_smul _ _
  have ht : Tendsto f (𝓝 0) (𝓝 0) := h0 ▸ (hf 0).continuousAt
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp (ht.eventually
    (((h.analyticAt_θχ_z b 0).continuousAt.eventually_ne hb).and (per_discrete h)))
  have hr2 : dist (r/2) 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  apply (smul_eq_zero.mp ((hr' hr2).2 ?_)).resolve_left (by positivity)
  rw [← sub_zero (f (r/2)), ← h0]
  refine separates_R h (hr' hr2).1 fun a => ?_
  have hd {t} (ht' : t ∈ Metric.ball (0 : ℝ) r) : HasDerivAt (R a b τ ∘ f) 0 t := by
    rw [← van a b _ (hr' ht').1]
    exact (analytic_R h a (hr' ht').1).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hf t)
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun _ hx => (hd hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (hd hx).deriv) (Metric.mem_ball_self hr) hr2

/-! ## Compactness and translations -/

def cell (g : ℕ) : Set (Coord g) := Set.Icc 0 1

lemma isCompact_cell : IsCompact (cell g) := isCompact_Icc

lemma shift_cell (x : Coord g) : ∃ n : Integral g, x + int n ∈ cell g := by
  refine ⟨fun i => -⌊x i⌋, fun i => ?_, fun i => ?_⟩
  · simpa [int_apply, Int.fract, sub_eq_add_neg] using Int.fract_nonneg (x i)
  · simpa [int_apply, Int.fract, sub_eq_add_neg] using (Int.fract_lt_one (x i)).le

lemma vec_shift_cell (h : IsSiegel τ) (z : Vec g) :
    ∃ n, ∃ x ∈ cell g, z + per τ n = WReal τ x := by
  obtain ⟨x, rfl⟩ := h.WReal_bijective.2 z
  obtain ⟨n, hn⟩ := shift_cell x
  exact ⟨n, _, hn, (map_add (WReal τ) x (int n)).symm⟩

variable {ι : Type*} {u : Ultrafilter ι}

lemma tendsto_add_per {t : ι → Mat g} (ht : Tendsto t u (𝓝 τ)) (hs : ∀ᶠ i in (u : Filter ι), IsSiegel (t i))
    (Z : ι → Vec g) :
    ∃ n : ι → Integral g, ∃ z, Tendsto (fun i => Z i + per (t i) (n i)) u (𝓝 z) := by
  obtain ⟨n, hn⟩ := (hs.mono fun i hi => vec_shift_cell hi (Z i)).choice
  obtain ⟨x, hx⟩ := hn.choice
  have he : ∀ᶠ i in (u : Filter ι), x i ∈ cell g := hx.mono fun i hi => hi.1
  obtain ⟨r, _, hr⟩ := isCompact_cell.ultrafilter_le_nhds' (u.map x) he
  change Tendsto x u (𝓝 r) at hr
  have hl := WReal_continuous.continuousAt.tendsto.comp (ht.prodMk_nhds hr)
  exact ⟨n, _, hl.congr' (hx.mono fun i hi => hi.2.symm)⟩

def factor (τ : Mat g) (n : Integral g) (z : Vec g) : ℂ :=
  (θexp τ z (fun i => (n (.inl i) : ℂ)))⁻¹

lemma factor_ne (τ : Mat g) (n z) : factor τ n z ≠ 0 := inv_ne_zero (θexp_ne_zero _ _ _)

def bracket (a : TChar g) (n : Integral g) : ℚ :=
  a.1 ⬝ᵥ (fun i => (n (.inr i) : ℚ)) - a.2 ⬝ᵥ (fun i => (n (.inl i) : ℚ))

lemma θχ_add_per (h : IsSiegel τ) (a n z) :
    θχ a τ (z + per τ n) = factor τ n z * phase (bracket a n) * θχ a τ z := by
  rw [per_split]
  exact θχ_translate_int h.1 a (n ∘ Sum.inl) (n ∘ Sum.inr) z

lemma norm_θχ_add_per (h : IsSiegel τ) (a n z) :
    ‖θχ a τ (z + per τ n)‖ = ‖factor τ n z‖ * ‖θχ a τ z‖ := by
  rw [θχ_add_per h, norm_mul, norm_mul, phase_norm, mul_one]

lemma θχ_add_per_ne (h : IsSiegel τ) (a n z) :
    θχ a τ (z + per τ n) ≠ 0 ↔ θχ a τ z ≠ 0 := by
  simp [θχ_add_per h, factor_ne]

lemma R_add_per (h : IsSiegel τ) (a b n z) :
    R a b τ (z + per τ n) = R a b τ z := by
  simp only [R, norm_div, norm_θχ_add_per h]
  rw [mul_div_mul_left _ _ (norm_ne_zero_iff.mpr (factor_ne _ _ _))]

lemma fderiv_R_add_per (h : IsSiegel τ) (a b n z) :
    fderiv ℝ (R a b τ) (z + per τ n) = fderiv ℝ (R a b τ) z := by
  rw [← fderiv_comp_add_right, funext (R_add_per h a b n)]

/-! ## Finite uniform extraction by ultrafilter compactness

We let finite characteristic sets increase to all rational characteristics,
as the parameter tends to a Siegel point. To prove an eventual statement
for all points/pairs, test along an ultrafilter in this limit. We can
translate points by periods to get convergence.

* Having a nonzero coordinate is immediate from the limit.
* For immersion, any sequence of nonzero kernel vectors would give
  a nonzero vector killed at the limit (normalize).
* For separation, if two testing points are not separated they must
  have the same limit (after further translation); if they are distinct,
  the limiting direction between them is then killed at that limit.
-/

lemma fderiv_R_uncurry (h : IsSiegel τ) (a) (hb : θχ b τ z ≠ 0) (v) :
    fderiv ℝ (Function.uncurry (R a b)) (τ, z) (0, v) =
      fderiv ℝ (R a b τ) z v := by
  have hd := (analytic_R_uncurry h a hb).differentiableAt.hasFDerivAt
  have hi := (hasFDerivAt_const (𝕜 := ℝ) τ z).prodMk (hasFDerivAt_id z)
  have he := (hd.comp z hi).fderiv
  exact (DFunLike.congr_fun he v).symm

section Helpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma secant {x v : E} {f : E → F} {f' : E →L[ℝ] F}
    (hf : HasStrictFDerivAt f f' x) {l : Filter ι} [l.NeBot] {p q : ι → E}
    (hp : Tendsto p l (𝓝 x)) (hq : Tendsto q l (𝓝 x))
    (hv : Tendsto (fun i => ‖p i - q i‖⁻¹ • (p i - q i)) l (𝓝 v))
    (he : ∀ᶠ i in l, f (p i) = f (q i)) : f' v = 0 := by
  apply neg_eq_zero.mp
  refine tendsto_nhds_unique_of_eventuallyEq ((f'.continuous.tendsto v).comp hv).neg
    (hf.isLittleO.norm_right.tendsto_inv_smul_nhds_zero.comp (hp.prodMk_nhds hq)) ?_
  filter_upwards [he] with i hi
  simp [hi, smul_sub]

lemma tendsto_direction [ProperSpace E] {p : ι → E} (hp : ∀ᶠ i in u, p i ≠ 0) :
    ∃ v : E, v ≠ 0 ∧ Tendsto (fun i => ‖p i‖⁻¹ • p i) u (𝓝 v) := by
  let f i := ‖p i‖⁻¹ • p i
  have he : ∀ᶠ i in u, f i ∈ Metric.sphere (0 : E) 1 := by
    filter_upwards [hp] with i hi
    simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜 := ℝ) hi
  obtain ⟨v, hv, ht⟩ := (isCompact_sphere _ _).ultrafilter_le_nhds' (u.map f) he
  exact ⟨v, by rintro rfl; simp at hv, ht⟩

lemma ultra_all {X : Type*} {P : ι → X → Prop}
    (h : ∀ f : ι → X, ∀ᶠ i in u, P i (f i)) : ∀ᶠ i in u, ∀ x, P i x := by
  by_contra! hn
  obtain ⟨f, hf⟩ := hn.choice
  exact (Ultrafilter.eventually_not.mp hf) (h f)

end Helpers

abbrev FiniteK (g : ℕ) := Finset (TChar g)

/-- Proportionality equations for absolute values. -/
def Cross (K : FiniteK g) (τ : Mat g) (z w : Vec g) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, ‖θχ a τ z‖ * ‖θχ b τ w‖ = ‖θχ b τ z‖ * ‖θχ a τ w‖

lemma Cross.shift (h : IsSiegel τ) {K : FiniteK g}
    (hc : Cross K τ z w) (n m) :
    Cross K τ (z + per τ n) (w + per τ m) := by
  intro a ha b hb
  simp only [norm_θχ_add_per h]
  rw [mul_mul_mul_comm, hc a ha b hb, mul_mul_mul_comm]

structure Separating (K : FiniteK g) (τ : Mat g) : Prop where
  siegel : IsSiegel τ
  nonzero (z : Vec g) : ∃ a ∈ K, θχ a τ z ≠ 0
  tangent (z v : Vec g) : (∀ a ∈ K, ∀ b ∈ K, θχ b τ z ≠ 0 → fderiv ℝ (R a b τ) z v = 0) → v = 0
  separates (z w : Vec g) : Cross K τ z w → w - z ∈ (per τ).range

section Ultra

variable {t : ι → Mat g} {K : ι → FiniteK g}
  (h : IsSiegel τ) (ht : Tendsto t u (𝓝 τ)) (hs : ∀ᶠ i in u, IsSiegel (t i))
  (hK : ∀ a, ∀ᶠ i in u, a ∈ K i)
include h ht

private lemma θ_limit (a) {Z : ι → Vec g} (hz : Tendsto Z u (𝓝 z)) :
    Tendsto (fun i => θχ a (t i) (Z i)) u (𝓝 (θχ a τ z)) := by
  have hm := (h.analyticAt_θχ_uncurry a z).continuousAt.tendsto.comp (ht.prodMk_nhds hz)
  exact hm

include hs hK

private lemma nonzero_ultra : ∀ᶠ i in u, ∀ z, ∃ a ∈ K i, θχ a (t i) z ≠ 0 := by
  refine ultra_all fun Z => ?_
  obtain ⟨n, z, hz⟩ := tendsto_add_per ht hs Z
  obtain ⟨a, ha⟩ := h.exists_theta_nonzero z
  filter_upwards [hs, hK a, (θ_limit h ht a hz).eventually_ne ha] with i hi hai hn
  exact ⟨a, hai, (θχ_add_per_ne hi _ _ _).mp hn⟩

private lemma tangent_ultra : ∀ᶠ i in u, ∀ z v,
    (∀ a ∈ K i, ∀ b ∈ K i, θχ b (t i) z ≠ 0 → fderiv ℝ (R a b (t i)) z v = 0) → v = 0 := by
  refine ultra_all fun Z => ultra_all fun V => Ultrafilter.eventually_imp.mpr fun he => ?_
  by_contra! hne
  obtain ⟨n, z, hz⟩ := tendsto_add_per ht hs Z
  obtain ⟨v, hv, hl⟩ := tendsto_direction hne
  refine hv (immersion h z v (fun a b hb => ?_))
  rw [← fderiv_R_uncurry h a hb]
  have hd := (analytic_R_uncurry h a hb).fderiv.continuousAt.tendsto.comp (ht.prodMk_nhds hz)
  have hm := (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    (hd.prodMk_nhds ((tendsto_const_nhds (x := (0 : Mat g))).prodMk_nhds hl))
  refine tendsto_nhds_unique_of_eventuallyEq hm tendsto_const_nhds ?_
  filter_upwards [hs, hK a, hK b, he, (θ_limit h ht b hz).eventually_ne hb]
    with i hi hai hbi hei hni
  dsimp only [Function.comp_apply]
  erw [fderiv_R_uncurry hi a hni, fderiv_R_add_per hi, map_smul,
    hei a hai b hbi ((θχ_add_per_ne hi _ _ _).mp hni), smul_zero]

omit hs in
private lemma local_sep_ultra {Z Y : ι → Vec g} (hz : Tendsto Z u (𝓝 z)) (hy : Tendsto Y u (𝓝 z))
    (hc : ∀ᶠ i in u, Cross (K i) (t i) (Z i) (Y i)) :
    ∀ᶠ i in u, Z i = Y i := by
  by_contra! hne
  obtain ⟨v, hv, hl⟩ := tendsto_direction (hne.mono fun i hi => sub_ne_zero.mpr hi)
  refine hv (immersion h z v (fun a b hb => ?_))
  rw [← fderiv_R_uncurry h a hb]
  refine secant (analytic_R_uncurry h a hb).hasStrictFDerivAt
    (ht.prodMk_nhds hz) (ht.prodMk_nhds hy) ?_ ?_
  · simpa [Prod.mk_sub_mk, Prod.norm_def, Prod.smul_mk] using!
      ((tendsto_const_nhds (x := (0 : Mat g))).prodMk_nhds hl)
  · filter_upwards [hc, hK a, hK b, (θ_limit h ht b hz).eventually_ne hb,
        (θ_limit h ht b hy).eventually_ne hb] with i hi hai hbi hz' hy'
    have eq := hi a hai b hbi
    rw [mul_comm ‖θχ b (t i) (Z i)‖] at eq
    simp only [Function.uncurry_apply_pair, R, norm_div]
    rw [(div_eq_div_iff (norm_ne_zero_iff.mpr hz') (norm_ne_zero_iff.mpr hy')).mpr eq]

private lemma middle_sep_ultra {Z Y : ι → Vec g} (hz : Tendsto Z u (𝓝 z)) (hy : Tendsto Y u (𝓝 w))
    (hc : ∀ᶠ i in u, Cross (K i) (t i) (Z i) (Y i)) :
    ∀ᶠ i in u, Y i - Z i ∈ (per (t i)).range := by
  have he : w - z ∈ (per τ).range := by
    obtain ⟨b, hb⟩ := h.exists_theta_nonzero z
    refine separates h (r := ‖θχ b τ w‖ / ‖θχ b τ z‖) (fun a => ?_)
    rw [div_mul_eq_mul_div, eq_div_iff (norm_ne_zero_iff.mpr hb), mul_comm, mul_comm ‖θχ b τ w‖]
    exact tendsto_nhds_unique_of_eventuallyEq
      ((θ_limit h ht b hz).norm.mul (θ_limit h ht a hy).norm)
      ((θ_limit h ht a hz).norm.mul (θ_limit h ht b hy).norm)
      (by filter_upwards [hc, hK b, hK a] with i hi hb ha using hi b hb a ha)
  obtain ⟨n, hn⟩ := he
  rw [eq_sub_iff_add_eq, add_comm] at hn
  have hl : Tendsto (fun i => Z i + per (t i) n) u (𝓝 w) := by
    have hl' := WReal_continuous.continuousAt.tendsto.comp
      (ht.prodMk_nhds (tendsto_const_nhds (x := int n)))
    rw [← hn]
    exact hz.add hl'
  have hlocal := local_sep_ultra h ht hK hl hy (by
    filter_upwards [hs, hc] with i hi hci
    simpa using hci.shift hi n 0)
  filter_upwards [hlocal] with i hi
  exact ⟨n, by rw [← hi, add_sub_cancel_left]⟩

private lemma sep_ultra : ∀ᶠ i in u, ∀ z w, Cross (K i) (t i) z w →
    w - z ∈ (per (t i)).range := by
  refine ultra_all fun Z => ultra_all fun Y => Ultrafilter.eventually_imp.mpr fun hc => ?_
  obtain ⟨n, z, hz⟩ := tendsto_add_per ht hs Z
  obtain ⟨m, w, hw⟩ := tendsto_add_per ht hs Y
  filter_upwards [middle_sep_ultra h ht hs hK hz hw
    ((hs.and hc).mono fun i hi => hi.2.shift hi.1 (n i) (m i))] with i hi
  obtain ⟨k, hk⟩ := hi
  exact ⟨k + n i - m i, by rw [map_sub, map_add, hk]; abel⟩

lemma separating_ultra : ∀ᶠ i in u, Separating (K i) (t i) := by
  filter_upwards [hs, nonzero_ultra h ht hs hK, tangent_ultra h ht hs hK, sep_ultra h ht hs hK]
    with i h₁ h₂ h₃ h₄ using ⟨h₁, h₂, h₃, h₄⟩

end Ultra

/-- Any sufficiently large finite set of characteristics is separating
throughout a neighborhood (among Siegel points). -/
theorem separating_eventually (h : IsSiegel τ) :
    ∀ᶠ K in atTop, ∀ᶠ t in 𝓝 τ, IsSiegel t → Separating K t := by
  suffices ∀ᶠ p : FiniteK g × Mat g in atTop ×ˢ 𝓝 τ, IsSiegel p.2 → Separating p.1 p.2 from this.curry
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  change ∀ᶠ p : FiniteK g × Mat g in u, IsSiegel p.2 → Separating p.1 p.2
  refine Ultrafilter.eventually_imp.mpr fun hs =>
    separating_ultra h (tendsto_snd.mono_left hu) hs fun a =>
      (tendsto_fst.mono_left hu).eventually (show ∀ᶠ K : FiniteK g in atTop, a ∈ K from ?_)
  filter_upwards [eventually_ge_atTop ({a} : FiniteK g)] with K hK
  exact hK (Finset.mem_singleton_self a)

end OAI.NumberTheory.Transcendence.Theta
