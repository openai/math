module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaBasic
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.NormalSeries

/-!
# Holomorphicity and immersivity of theta coordinates

Ratios of theta functions with rational characteristics separate tangent
vectors in both Siegel and fiber directions. This includes the theta-null
map detecting Siegel tangents, even at points with extra automorphisms.
Proof: extract Fourier coefficients using variation in the second
characteristic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

open Complex (I)
open MatrixAnalytic Analytic Filter Topology
open scoped Real

variable {g : ℕ} {τ : Mat g}

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {a b z : E → Fin g → ℂ} {f : E → Mat g}

lemma analyticAt_θterm (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x)
    (hf : AnalyticAt ℂ f x) (hz : AnalyticAt ℂ z x) (n) :
    AnalyticAt ℂ (fun y => θterm (a y) (b y) (f y) (z y) n) x :=
  analyticAt_θexp hf (hz.fun_add hb) (analyticAt_const.fun_add ha)

lemma normal_θ (hs : IsSiegel (f x)) (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x)
    (hf : AnalyticAt ℂ f x) (hz : AnalyticAt ℂ z x) :
    NormalSeriesAt (fun n y => θterm (a y) (b y) (f y) (z y) n) x := by
  obtain ⟨M, hm, he⟩ := θterm_majorant ha.continuousAt hb.continuousAt
    hf.continuousAt hs hz.continuousAt
  refine ⟨M, hm, ?_⟩
  filter_upwards [he, ha.eventually_analyticAt, hb.eventually_analyticAt,
    hf.eventually_analyticAt, hz.eventually_analyticAt] with y hy ha hb hf hz n
  exact ⟨(analyticAt_θterm ha hb hf hz n).differentiableAt, hy n⟩

lemma analyticAt_θ_uncurry
    (p : (Fin g → ℂ) × (Fin g → ℂ) × Mat g × (Fin g → ℂ))
    (h : IsSiegel p.2.2.1) :
    AnalyticAt ℂ (fun q => θ q.1 q.2.1 q.2.2.1 q.2.2.2) p := by
  unfold θ
  exact (normal_θ (x := p) (f := fun q => q.2.2.1)
    (a := Prod.fst) (b := fun q => q.2.1) (z := fun q => q.2.2.2)
    h analyticAt_fst (analyticAt_fst.comp analyticAt_snd)
    (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))
    (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).analyticAt

lemma analyticAt_θ (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x)
    (hf : AnalyticAt ℂ f x) (hz : AnalyticAt ℂ z x) (hs : IsSiegel (f x)) :
    AnalyticAt ℂ (fun y => θ (a y) (b y) (f y) (z y)) x := by
  exact (analyticAt_θ_uncurry (a x, b x, f x, z x) hs).comp
    (f := fun y => (a y, b y, f y, z y)) (ha.prod (hb.prod (hf.prod hz)))

lemma analyticAt_θχ (χ : TChar g)
    (hf : AnalyticAt ℂ f x) (hz : AnalyticAt ℂ z x) (hs : IsSiegel (f x)) :
    AnalyticAt ℂ (fun y => θχ χ (f y) (z y)) x :=
  analyticAt_θ analyticAt_const analyticAt_const hf hz hs

lemma IsSiegel.analyticAt_θχ_z (h : IsSiegel τ) (χ : TChar g) (z) :
    AnalyticAt ℂ (θχ χ τ) z :=
  analyticAt_θχ χ analyticAt_const analyticAt_id h

lemma IsSiegel.analyticAt_θχ_uncurry (h : IsSiegel τ) (χ : TChar g) (z) :
    AnalyticAt ℂ (Function.uncurry (θχ χ)) (τ, z) :=
  analyticAt_θχ χ analyticAt_fst analyticAt_snd h

lemma IsSiegel.analyticAt_θ₀ (h : IsSiegel τ) (χ : TChar g) :
    AnalyticAt ℂ (θ₀ χ) τ :=
  analyticAt_θχ χ analyticAt_id analyticAt_const h

end Analytic

/-- Quotient rule with denominator cleared. -/
lemma fderiv_ratio_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {f b : E → ℂ}
    (hf : AnalyticAt ℂ f x) (hb : AnalyticAt ℂ b x) (hne : b x ≠ 0) (v : E) :
    b x ^ 2 * fderiv ℂ (fun y => f y / b y) x v =
      b x * fderiv ℂ f x v - f x * fderiv ℂ b x v := by
  have he : f =ᶠ[𝓝 x] fun y => (f y / b y) * b y := by
    filter_upwards [hb.continuousAt.eventually_ne hne] with y hy
    exact (div_mul_cancel₀ _ hy).symm
  rw [he.fderiv_eq, fderiv_fun_mul (hf.fun_div hb hne).differentiableAt hb.differentiableAt]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [mul_add, ← mul_assoc (b x), mul_div_cancel₀ _ hne]
  ring

/-! ## Immersion -/

abbrev PairSpace (g : ℕ) := Mat g × (Fin g → ℂ)

variable {z : Fin g → ℂ}

/-- The linear part of the exponent. -/
def θmode (u : Fin g → ℂ) : PairSpace g →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => π * I * (u ⬝ᵥ p.1 *ᵥ u + 2 * (u ⬝ᵥ p.2))
    map_add' := by intros; simp [add_mulVec, dotProduct_add]; ring
    map_smul' := by intros; simp [smul_mulVec, dotProduct_smul]; ring
  }

lemma hasFDerivAt_θexp (u : Fin g → ℂ) (p : PairSpace g) :
    HasFDerivAt (fun q : PairSpace g => θexp q.1 q.2 u)
      (θexp p.1 p.2 u • θmode u) p :=
  (θmode u).hasFDerivAt.cexp

lemma hasFDerivAt_θterm_zero (p : PairSpace g) (n) :
    HasFDerivAt (fun q : PairSpace g => θterm 0 0 q.1 q.2 n)
      (θterm 0 0 p.1 p.2 n • θmode (fun i => n i)) p := by
  simpa [θterm] using hasFDerivAt_θexp (fun i => n i) p

lemma IsSiegel.hasSum_theta_tangent (h : IsSiegel τ) (z) (v : PairSpace g) (s : ℂ)
    (b : Fin g → ℚ) :
    HasSum
      (fun n => (θterm 0 0 τ z n * (θmode (fun i => n i) v - s)) * θfreq n b)
      (fderiv ℂ (Function.uncurry (θχ (0,b))) (τ, z) v - s * θχ (0,b) τ z) := by
  let w := fun i => (b i : ℂ)
  let t := fun n (q : PairSpace g) => θterm 0 w q.1 q.2 n
  have he : Function.uncurry (θχ (0,b)) = fun q : PairSpace g => ∑' n, t n q :=
    funext (fun q => θχ_zero_first q.1 b q.2)
  have hn : NormalSeriesAt t (τ, z) :=
    normal_θ h analyticAt_const analyticAt_const analyticAt_fst analyticAt_snd
  rw [he, θχ_zero_first]
  have hd := (hn.hasSum_fderiv_apply v).sub (hn.summable.hasSum.mul_left s)
  refine hd.congr_fun fun n => ?_
  have het : t n = fun q => θterm 0 0 q.1 q.2 n * θfreq n b :=
    funext (fun q => θterm_zero_first q.1 b q.2 n)
  rw [het, ((hasFDerivAt_θterm_zero (τ, z) n).mul_const (θfreq n b)).fderiv]
  change _ = θfreq n b * (θterm 0 0 τ z n * θmode (fun i => n i) v) -
      s * (θterm 0 0 τ z n * θfreq n b)
  ring

lemma theta_modes_detect (v : PairSpace g) (hsym : v.1.IsSymm) (s : ℂ)
    (h : ∀ n : Fin g → ℤ, θmode (fun i => n i) v = s) : v = 0 := by
  let c := fun (n : Fin g → ℤ) i => (n i : ℂ)
  change ∀ n : Fin g → ℤ,
    π * I * (c n ⬝ᵥ v.1 *ᵥ c n + 2 * (c n ⬝ᵥ v.2)) = s at h
  have hc0 : c 0 = 0 := by ext; simp [c]
  have hs : s = 0 := by rw [← h 0, hc0]; simp
  subst s
  have hpi : (π : ℂ) * I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  simp only [mul_eq_zero, hpi, false_or] at h
  have hcs (i) : c (Pi.single i 1) = Pi.single i 1 := by
    ext; simp [c, Pi.single_apply]
  have hsng (i) : v.1 i i + 2 * v.2 i = 0 := by
    simpa [hcs, mulVec_single_one] using h (Pi.single i 1)
  have hf (i j) : v.1 i j = 0 := by
    have he (a b) : c (a + b) = c a + c b := by ext; simp [c]
    have e := h (Pi.single i 1 + Pi.single j 1)
    simp [he, hcs, mulVec_add, add_dotProduct,
      hsym.apply i j] at e
    linear_combination (e - hsng i - hsng j) / 2
  refine Prod.ext (Matrix.ext hf) ?_
  funext i
  simpa [hf] using hsng i

private lemma extend_chars (f k : (Fin g → ℂ) → ℂ)
    (hf : ∀ x, AnalyticAt ℂ f x) (hk : ∀ x, AnalyticAt ℂ k x)
    (hw : ∃ b : Fin g → ℚ, f (fun i => b i) ≠ 0)
    (h : ∀ b : Fin g → ℚ, f (fun i => b i) ≠ 0 → k (fun i => b i) = 0)
    (b : Fin g → ℚ) : k (fun i => b i) = 0 := by
  let c := fun x : Fin g → ℝ => Complex.ofReal ∘ x
  have hc (x) : AnalyticAt ℝ c x :=
    .pi fun i => (Complex.ofRealCLM.analyticAt _).comp (analyticAt_id.pi_apply i)
  have haf : AnalyticOnNhd ℝ (f ∘ c) Set.univ :=
    fun x _ => (hf _).restrictScalars.comp (hc x)
  have hak : AnalyticOnNhd ℝ (k ∘ c) Set.univ :=
    fun x _ => (hk _).restrictScalars.comp (hc x)
  let r := fun (b : Fin g → ℚ) i => (b i : ℝ)
  have hr : DenseRange r := DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have hcr (a) : c (r a) = fun i => (a i : ℂ) := by ext; simp [c, r]
  have he (x) : (f ∘ c) x = 0 ∨ (k ∘ c) x = 0 := by
    refine hr.induction_on x ?_ ?_
    · exact (isClosed_eq (continuousOn_univ.mp haf.continuousOn) continuous_const).union
        (isClosed_eq (continuousOn_univ.mp hak.continuousOn) continuous_const)
    · intro a
      simp only [Function.comp_apply, hcr]
      exact or_iff_not_imp_left.mpr (h a)
  obtain ⟨a, ha⟩ := hw
  have hane : (f ∘ c) (r a) ≠ 0 := by simpa only [Function.comp_apply, hcr] using ha
  have heu : k ∘ c = fun _ => 0 := by
    refine hak.eq_of_eventuallyEq analyticOnNhd_const (z₀ := r a) ?_
    filter_upwards [(haf _ (Set.mem_univ _)).continuousAt.eventually_ne hane] with x hx
    exact (he x).resolve_left hx
  simpa only [Function.comp_apply, hcr] using congrFun heu (r b)

lemma IsSiegel.theta_tangent_detect (h : IsSiegel τ)
    (v : PairSpace g) (hsym : v.1.IsSymm) (s : ℂ)
    (hv : ∀ b : Fin g → ℚ, θχ (0,b) τ z ≠ 0 →
      fderiv ℂ (Function.uncurry (θχ (0,b))) (τ, z) v = s * θχ (0,b) τ z) :
    v = 0 := by
  -- Extend from the characteristics with nonzero theta value to all.
  let t (w : Fin g → ℂ) (q : PairSpace g) := θ 0 w q.1 q.2
  let k w := fderiv ℂ (t w) (τ, z) v - s * t w (τ, z)
  have ht (w) : AnalyticAt ℂ (Function.uncurry t) (w, (τ, z)) :=
    analyticAt_θ analyticAt_const analyticAt_fst
      (analyticAt_fst.comp analyticAt_snd) (analyticAt_snd.comp analyticAt_snd) h
  have hf (w) : AnalyticAt ℂ (fun b => t b (τ, z)) w :=
    (ht w).comp (f := fun b => (b, (τ, z))) (analyticAt_id.prod analyticAt_const)
  have hk (w) : AnalyticAt ℂ k w :=
    ((analyticAt_fderiv_snd (ht w)).clm_apply analyticAt_const).sub
      (analyticAt_const.mul (hf w))
  have heq (b : Fin g → ℚ) :
      Function.uncurry (θχ (0,b)) = t (fun i => b i) := funext (fun q => θχ_zero_first ..)
  have hzero (b : Fin g → ℚ) : k (fun i => b i) = 0 := by
    refine extend_chars (fun w => t w (τ, z)) k hf hk (h.exists_theta_nonzero_left_zero z) ?_ b
    intro a ha
    unfold k
    rw [← heq a] at ha ⊢
    exact sub_eq_zero.mpr (hv a ha)
  -- Extract coefficients.
  let c (n : Fin g → ℤ) := θterm 0 0 τ z n * (θmode (fun i => n i) v - s)
  have hc : Summable c := by
    simpa [θfreq, c] using (h.hasSum_theta_tangent z v s 0).summable
  have hsum (b) : ∑' n, c n * θfreq n b = 0 := by
    unfold c
    rw [(h.hasSum_theta_tangent z v s b).tsum_eq, heq, θχ_zero_first]
    exact hzero b
  refine theta_modes_detect v hsym s (fun n => sub_eq_zero.mp ?_)
  exact (mul_eq_zero.mp (θfreq_unique c hc hsum n)).resolve_left (θterm_ne_zero _ _ _ _ _)

/-- Theta ratios detect all joint tangent vectors. It's enough to use
numerators with first characteristic zero and nonvanishing value. -/
lemma IsSiegel.theta_immersion' (h : IsSiegel τ) {χ : TChar g} (hne : θχ χ τ z ≠ 0)
    (v : PairSpace g) (hsym : v.1.IsSymm)
    (hv : ∀ b : Fin g → ℚ, θχ (0,b) τ z ≠ 0 →
      fderiv ℂ (fun q : PairSpace g => θχ (0,b) q.1 q.2 / θχ χ q.1 q.2) (τ, z) v = 0) :
    v = 0 := by
  let d := fderiv ℂ (Function.uncurry (θχ χ)) (τ, z) v
  apply h.theta_tangent_detect (z := z) v hsym (d / θχ χ τ z)
  intro b hb
  rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm, mul_comm d]
  apply sub_eq_zero.mp
  exact (fderiv_ratio_mul (h.analyticAt_θχ_uncurry (0,b) z)
    (h.analyticAt_θχ_uncurry χ z) hne v).symm.trans (mul_eq_zero_of_right _ (hv b hb))

lemma IsSiegel.theta_immersion (h : IsSiegel τ) {χ : TChar g} (hne : θχ χ τ z ≠ 0)
    (v : PairSpace g) (hsym : v.1.IsSymm)
    (hv : ∀ a : TChar g, θχ a τ z ≠ 0 →
      fderiv ℂ (fun q : PairSpace g => θχ a q.1 q.2 / θχ χ q.1 q.2) (τ, z) v = 0) :
    v = 0 :=
  h.theta_immersion' hne v hsym (fun b => hv (0,b))

lemma IsSiegel.theta_immersion_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {f : E → PairSpace g} (h : IsSiegel (f x).1)
    (hf : DifferentiableAt ℂ f x) {χ : TChar g} (hne : θχ χ (f x).1 (f x).2 ≠ 0)
    (v : E) (hsym : (fderiv ℂ f x v).1.IsSymm)
    (hv : ∀ a : TChar g, θχ a (f x).1 (f x).2 ≠ 0 →
      fderiv ℂ (fun y => θχ a (f y).1 (f y).2 / θχ χ (f y).1 (f y).2) x v = 0) :
    fderiv ℂ f x v = 0 := by
  refine h.theta_immersion hne _ hsym (fun a ha => ?_)
  let k := fun q : PairSpace g => θχ a q.1 q.2 / θχ χ q.1 q.2
  have hk : AnalyticAt ℂ k (f x) :=
    (h.analyticAt_θχ_uncurry a _).fun_div (h.analyticAt_θχ_uncurry χ _) hne
  have he : fderiv ℂ (k ∘ f) x v = 0 := hv a ha
  rw [fderiv_comp x hk.differentiableAt hf] at he
  exact he

lemma IsSiegel.theta_immersion_z (h : IsSiegel τ) {χ : TChar g} (hne : θχ χ τ z ≠ 0)
    (v : Fin g → ℂ)
    (hv : ∀ a : TChar g, θχ a τ z ≠ 0 →
      fderiv ℂ (fun w => θχ a τ w / θχ χ τ w) z v = 0) :
    v = 0 := by
  have hd := (hasFDerivAt_const (𝕜 := ℂ) τ z).prodMk (hasFDerivAt_id z)
  have hs : (fderiv ℂ (fun w => (τ, w)) z v).1.IsSymm := by
    erw [hd.fderiv]
    exact isSymm_zero
  have he := IsSiegel.theta_immersion_param (f := fun w => (τ, w)) (x := z)
    h hd.differentiableAt hne v hs hv
  erw [hd.fderiv] at he
  exact congrArg Prod.snd he

lemma IsSiegel.theta0_immersion (h : IsSiegel τ) {χ : TChar g} (hne : θ₀ χ τ ≠ 0)
    (v : Mat g) (hsym : v.IsSymm)
    (hv : ∀ a : TChar g, θ₀ a τ ≠ 0 →
      fderiv ℂ (fun t => θ₀ a t / θ₀ χ t) τ v = 0) :
    v = 0 := by
  have hd := (hasFDerivAt_id (𝕜 := ℂ) τ).prodMk (hasFDerivAt_const (0 : Fin g → ℂ) τ)
  have he := IsSiegel.theta_immersion_param (f := fun t => (t, 0)) (x := τ)
    h hd.differentiableAt hne v (by erw [hd.fderiv]; exact hsym) hv
  erw [hd.fderiv] at he
  exact congrArg Prod.fst he

end OAI.NumberTheory.Transcendence.Exponential.Siegel
