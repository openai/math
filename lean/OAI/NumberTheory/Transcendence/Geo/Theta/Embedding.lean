module

public import OAI.NumberTheory.Transcendence.Geo.Theta.Separation
import OAI.NumberTheory.Transcendence.Geo.Analytic.Montel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Theta

open Exponential.Siegel Filter Matrix Topology
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {τ : Mat g}

/-- Data specifying a powered theta map. -/
structure Power (g : ℕ) where
  K : FiniteK g
  den : TChar g
  d : ℕ
  pos : 0 < d
  clears : ∀ a ∈ K, ∀ n, phase (bracket a n) ^ d = 1

namespace Power

def Good (P : Power g) (τ : Mat g) : Prop :=
  Separating P.K τ ∧ θ₀ P.den τ ≠ 0

lemma bracket_add (a : TChar g) (m n) :
    bracket a (m + n) = bracket a m + bracket a n := by
  simp [bracket, dotProduct, mul_add, Finset.sum_add_distrib]
  ring


lemma clearing (K : FiniteK g) :
    ∃ d : ℕ, 0 < d ∧ ∀ a ∈ K, ∀ n, phase (bracket a n) ^ d = 1 := by
  let f (p : K × Idx g) := (bracket p.1 (Pi.single p.2 1)).den
  let d := ∏ p, f p
  refine ⟨d, Finset.prod_pos (fun _ _ => Rat.den_pos _), fun a ha n => ?_⟩
  have h0 : phase (bracket a 0) ^ d = 1 := by simp [bracket, dotProduct]
  induction n using Pi.single_induction with
  | zero => exact h0
  | add _ _ e e' => rw [bracket_add, phase_add, mul_pow, e, e', one_mul]
  | single i x =>
    have h1 : phase (bracket a (Pi.single i 1)) ^ d = 1 := by
      obtain ⟨k, hk⟩ : (bracket a (Pi.single i 1)).den ∣ d :=
        Finset.dvd_prod_of_mem f (Finset.mem_univ ((⟨a, ha⟩, i) : K × Idx g))
      rw [hk, pow_mul, phase_pow_den, one_pow]
    induction x using Int.induction_on with
    | zero => simpa using h0
    | succ x ih => rw [Pi.single_add, bracket_add, phase_add, mul_pow, ih, h1, one_mul]
    | pred x ih =>
      rw [← mul_one (phase _ ^ d), ← h1]
      rw [← mul_pow, ← phase_add, ← bracket_add, ← Pi.single_add, sub_add_cancel, ih, h1]

theorem exists_good (h : IsSiegel τ) (K₀ : FiniteK g) :
    ∃ P : Power g, K₀ ⊆ P.K ∧ ∀ᶠ t in 𝓝 τ, IsSiegel t → P.Good t := by
  obtain ⟨K, hK₀, hK⟩ := ((eventually_ge_atTop K₀).and (separating_eventually h)).exists
  obtain ⟨d, hp, hd⟩ := clearing K
  obtain ⟨a, ha⟩ := h.exists_theta0_nonzero
  refine ⟨⟨K, a, d, hp, hd⟩, hK₀, ?_⟩
  filter_upwards [hK, (h.analyticAt_θ₀ a).continuousAt.eventually_ne ha] with t h₁ h₂ ht using ⟨h₁ ht, h₂⟩

variable (P : Power g)

/-- Powered theta tuple, normalized by a value at the origin. -/
def F (τ : Mat g) (z : Vec g) (a : P.K) : ℂ :=
  (θχ a τ z / θ₀ P.den τ) ^ P.d

def autom (τ : Mat g) (n : Integral g) (z : Vec g) : ℂ :=
  factor τ n z ^ P.d

lemma autom_ne (τ : Mat g) (n z) : P.autom τ n z ≠ 0 :=
  pow_ne_zero _ (factor_ne _ _ _)

lemma autom_continuous (n : Integral g) :
    Continuous (fun p : Mat g × Vec g => P.autom p.1 n p.2) := by
  unfold autom factor
  exact (Continuous.inv₀ (by unfold θexp; fun_prop) (fun _ => θexp_ne_zero _ _ _)).pow _

lemma F_add_per (h : IsSiegel τ) (z n) :
    P.F τ (z + per τ n) = P.autom τ n z • P.F τ z := by
  funext a
  rw [F, θχ_add_per h, mul_div_assoc, mul_pow, mul_pow, P.clears a a.property, mul_one]
  rfl

variable {P : Power g} {z w : Vec g}

namespace Good

variable (h : P.Good τ)
include h

lemma siegel : IsSiegel τ := h.1.siegel

lemma F_ne (z) : P.F τ z ≠ 0 := by
  obtain ⟨a, ha, hne⟩ := h.1.nonzero z
  exact fun e => pow_ne_zero P.d (div_ne_zero hne h.2) (congrFun e ⟨a, ha⟩)

lemma analytic_uncurry (z) : AnalyticAt ℂ (Function.uncurry P.F) (τ, z) := by
  refine analyticAt_pi_iff.mpr fun a => ?_
  have den := (h.siegel.analyticAt_θ₀ P.den).comp (analyticAt_fst (p := (τ, z)))
  exact ((h.siegel.analyticAt_θχ_uncurry a z).fun_div den h.2).fun_pow _

lemma analytic_F (z) : AnalyticAt ℂ (P.F τ) z :=
  (h.analytic_uncurry z).comp (analyticAt_const.prod analyticAt_id)

lemma analytic_coord (z a) : AnalyticAt ℂ (fun y => P.F τ y a) z :=
  analyticAt_pi_iff.mp (h.analytic_F z) a

lemma ratio (z) (a b : P.K) :
    P.F τ z a / P.F τ z b = (θχ a τ z / θχ b τ z) ^ P.d := by
  rw [F, F, ← div_pow, div_div_div_cancel_right₀ h.2]

lemma separates {c : ℂ} (he : P.F τ w = c • P.F τ z) : w - z ∈ (per τ).range := by
  refine h.1.separates z w (fun a ha b hb => ?_)
  have e : ‖P.F τ z ⟨a, ha⟩‖ * ‖P.F τ w ⟨b, hb⟩‖ = ‖P.F τ z ⟨b, hb⟩‖ * ‖P.F τ w ⟨a, ha⟩‖ := by
    simp only [he, Pi.smul_apply, norm_smul]
    ring
  simp only [F, norm_pow, norm_div, ← mul_pow, div_mul_div_comm] at e
  obtain hpow := (pow_left_inj₀ (by positivity) (by positivity) P.pos.ne').mp e
  exact div_left_inj' (mul_ne_zero (norm_ne_zero_iff.mpr h.2) (norm_ne_zero_iff.mpr h.2)) |>.mp hpow

lemma tangent (v : Vec g)
    (hv : ∀ a b, P.F τ z b ≠ 0 →
      fderiv ℂ (fun y => P.F τ y a / P.F τ y b) z v = 0) : v = 0 := by
  refine h.1.tangent z v (fun a ha b hb hbn => ?_)
  by_cases han : θχ a τ z = 0
  · rw [fderiv_R_zero han]; rfl
  let f y := θχ a τ y / θχ b τ y
  have hd : DifferentiableAt ℂ f z :=
    ((h.siegel.analyticAt_θχ_z a z).fun_div (h.siegel.analyticAt_θχ_z b z) hbn).differentiableAt
  have hd0 : fderiv ℂ f z v = 0 := by
    have ht := hv ⟨a, ha⟩ ⟨b, hb⟩ (pow_ne_zero _ (div_ne_zero hbn h.2))
    simp_rw [h.ratio] at ht
    rw [fderiv_fun_pow _ hd, _root_.smul_apply, smul_eq_mul, nsmul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.mpr P.pos.ne') (pow_ne_zero _ (div_ne_zero han hbn)))
  have de := ((analytic_sq _).differentiableAt.hasFDerivAt.comp z
    (hd.hasFDerivAt.restrictScalars ℝ)).fderiv
  erw [de, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', hd0, map_zero]

end Good

/-! ## Quadratic identities -/

variable (P τ)

/-- Quadratic gauge. -/
def gauge (τ : Mat g) (x : Rational g) : ℂ :=
  θexp τ 0 (fun i => (x (.inl i) : ℂ)) ^ P.d

/-- Arithmetic representative for torsion values. -/
def G (τ : Mat g) (x : Rational g) (a : P.K) : ℂ :=
  (charFactor x a * (θ₀ (a.val + char x) τ / θ₀ P.den τ)) ^ P.d

lemma gauge_ne (x) : P.gauge τ x ≠ 0 :=
  pow_ne_zero _ (θexp_ne_zero _ _ _)

lemma G_eq {τ : Mat g} (h : IsSiegel τ) (x) :
    P.G τ x = P.gauge τ x • P.F τ (tors τ x) := by
  funext a
  rw [Pi.smul_apply, smul_eq_mul, F, G, gauge, ← zero_add (tors τ x), θχ_add_tors h,
    torsFactor, ← mul_pow, ← mul_div_assoc (θexp _ _ _), ← mul_assoc,
    mul_inv_cancel₀ (θexp_ne_zero _ _ _), one_mul, mul_div_assoc]
  rfl

lemma θexp_parallelogram (z w u v) :
    θexp τ (z - w) (u - v) * θexp τ (z + w) (u + v) =
      θexp τ z u ^ 2 * θexp τ w v ^ 2 := by
  simp only [sq, θexp, ← Complex.exp_add, mulVec_add, mulVec_sub, add_dotProduct,
    sub_dotProduct, dotProduct_add, dotProduct_sub]
  congr 1
  ring

lemma θexp_nsmul (z u) (k : ℕ) :
    θexp τ (k • z) (k • u) = θexp τ z u ^ (k ^ 2) := by
  rw [θexp, θexp, ← Complex.exp_nat_mul]
  congr 1
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, Nat.cast_pow]
  simp only [nsmul_eq_mul]
  ring

private def ql : Rational g →+ Vec g where
  toFun x i := x (.inl i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private def il : Integral g →+ Vec g where
  toFun x i := x (.inl i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private lemma gauge_ql (x) : P.gauge τ x = θexp τ 0 (ql x) ^ P.d := rfl
private lemma autom_il (n z) : P.autom τ n z = (θexp τ z (il n))⁻¹ ^ P.d := rfl

lemma gauge_parallelogram (x y) :
    P.gauge τ (x - y) * P.gauge τ (x + y) = P.gauge τ x ^ 2 * P.gauge τ y ^ 2 := by
  have h := θexp_parallelogram τ 0 0 (ql x) (ql y)
  rw [sub_zero, add_zero] at h
  simp only [gauge_ql, map_sub, map_add]
  rw [← mul_pow, h]
  ring

lemma gauge_nsmul (x) (k : ℕ) :
    P.gauge τ (k • x) = P.gauge τ x ^ (k ^ 2) := by
  have h := θexp_nsmul τ 0 (ql x) k
  rw [smul_zero] at h
  rw [gauge_ql, gauge_ql, map_nsmul, h, pow_right_comm]

lemma autom_parallelogram (z w n m) :
    P.autom τ (n - m) (z - w) * P.autom τ (n + m) (z + w) =
      P.autom τ n z ^ 2 * P.autom τ m w ^ 2 := by
  simp only [autom_il, map_sub, map_add]
  rw [← mul_pow, ← mul_inv, θexp_parallelogram, mul_inv, ← inv_pow, ← inv_pow]
  ring

lemma autom_nsmul (z n) (k : ℕ) :
    P.autom τ (k • n) (k • z) = P.autom τ n z ^ (k ^ 2) := by
  rw [autom_il, autom_il, map_nsmul, θexp_nsmul, ← inv_pow, pow_right_comm]

lemma autom_zero (z) : P.autom τ 0 z = 1 := by simp [autom_il, θexp]

/-! ## Sections -/

structure Section (τ : Mat g) (D : ℕ) (f : Vec g → ℂ) : Prop where
  analytic (z : Vec g) : AnalyticAt ℂ f z
  shift (z : Vec g) (n) : f (z + per τ n) = P.autom τ n z ^ D * f z

variable {P τ}
variable {D : ℕ} {f f' : Vec g → ℂ}

lemma Section.continuous (hf : P.Section τ D f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun z => (hf.analytic z).continuousAt

lemma Section.sub (hf : P.Section τ D f) (hf' : P.Section τ D f') :
    P.Section τ D (fun z => f z - f' z) where
  analytic z := (hf.analytic z).fun_sub (hf'.analytic z)
  shift z n := by rw [hf.shift, hf'.shift, mul_sub]

lemma Section.const_mul (hf : P.Section τ D f) (c : ℂ) :
    P.Section τ D (fun z => c * f z) where
  analytic z := analyticAt_const.fun_mul (hf.analytic z)
  shift z n := by rw [hf.shift, mul_left_comm]

lemma Section.sum {ι : Type*} {f : ι → Vec g → ℂ} {s : Finset ι}
    (hf : ∀ i ∈ s, P.Section τ D (f i)) :
    P.Section τ D (fun z => ∑ i ∈ s, f i z) where
  analytic z := Finset.analyticAt_fun_sum _ fun i hi => (hf i hi).analytic z
  shift z n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => (hf i hi).shift z n

lemma Good.mult_section (h : P.Good τ) (k : ℕ) (a : P.K) :
    P.Section τ (k ^ 2) (fun z => P.F τ (k • z) a) where
  analytic z := by
    simp only [← Nat.cast_smul_eq_nsmul ℂ]
    exact (h.analytic_coord _ a).comp (analyticAt_const.fun_smul analyticAt_id)
  shift z n := by
    rw [smul_add, ← map_nsmul, P.F_add_per h.siegel, P.autom_nsmul]
    rfl

/-! ## The addition tuple -/

section
variable {ι R₀ : Type*} [CommSemiring R₀]

def tuple (D : ℕ) (u v x y : ι → R₀) (p : ι × ι × ι × ι) : R₀ :=
  u p.1 * (v p.2.1 * (x p.2.2.1 ^ (D - 2) * y p.2.2.2 ^ (D - 2)))

lemma tuple_smul (hD : 2 ≤ D) (u v x y : ι → R₀) {a b c d : R₀}
    (he : a * b = c ^ 2 * d ^ 2) :
    tuple D (a • u) (b • v) (c • x) (d • y) =
      (c ^ D * d ^ D) • tuple D u v x y := by
  have hc : c ^ D * d ^ D = (a * b) * (c ^ (D - 2) * d ^ (D - 2)) := by
    rw [he, mul_mul_mul_comm (c^2), ← pow_add, ← pow_add, Nat.add_sub_cancel' hD]
  funext p
  simp only [tuple, Pi.smul_apply, smul_eq_mul, mul_pow, hc]
  ac_rfl

lemma tuple_ne [NoZeroDivisors R₀] {u v x y : ι → R₀} (D : ℕ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) : tuple D u v x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hy
  have : Nontrivial R₀ := ⟨_, _, hi⟩
  exact fun e => mul_ne_zero hi (mul_ne_zero hj (mul_ne_zero (pow_ne_zero _ hk) (pow_ne_zero _ hl)))
    (congrFun e (i, j, k, l))

end

abbrev Output (P : Power g) := P.K × P.K × P.K × P.K

def Fadd (P : Power g) (τ : Mat g) (D : ℕ) (z w : Vec g) : P.Output → ℂ :=
  tuple D (P.F τ (z - w)) (P.F τ (z + w)) (P.F τ z) (P.F τ w)

def Gadd (P : Power g) (τ : Mat g) (D : ℕ) (x y : Rational g) : P.Output → ℂ :=
  tuple D (P.G τ (x - y)) (P.G τ (x + y)) (P.G τ x) (P.G τ y)

lemma Gadd_eq (P : Power g) (h : IsSiegel τ) (hD : 2 ≤ D) (x y) :
    P.Gadd τ D x y =
      (P.gauge τ x ^ D * P.gauge τ y ^ D) • P.Fadd τ D (tors τ x) (tors τ y) := by
  simp only [Gadd, P.G_eq h, map_add, map_sub]
  exact tuple_smul hD _ _ _ _ (P.gauge_parallelogram τ x y)

lemma Fadd_shift (P : Power g) (h : IsSiegel τ) (hD : 2 ≤ D) (z w n m) :
    P.Fadd τ D (z + per τ n) (w + per τ m) =
      (P.autom τ n z ^ D * P.autom τ m w ^ D) • P.Fadd τ D z w := by
  rw [Fadd, add_sub_add_comm, ← map_sub, add_add_add_comm z _ w, ← map_add]
  simp only [P.F_add_per h]
  exact tuple_smul hD _ _ _ _ (P.autom_parallelogram τ z w n m)

lemma Good.analytic_Fadd (h : P.Good τ) (D : ℕ) (q : P.Output) (p) :
    AnalyticAt ℂ (fun p : Vec g × Vec g => P.Fadd τ D p.1 p.2 q) p := by
  have a := h.analytic_coord
  exact ((a _ _).fun_comp (analyticAt_fst.fun_sub analyticAt_snd)).fun_mul
    (((a _ _).fun_comp (analyticAt_fst.fun_add analyticAt_snd)).fun_mul
      ((((a _ _).fun_comp analyticAt_fst).fun_pow _).fun_mul
        (((a _ _).fun_comp analyticAt_snd).fun_pow _)))

lemma Good.add_left_section (h : P.Good τ) (hD : 2 ≤ D) (w q) :
    P.Section τ D (fun z => P.Fadd τ D z w q) where
  analytic z := (h.analytic_Fadd D q (z, w)).comp (f := fun z => (z,w)) (analyticAt_id.prod analyticAt_const)
  shift z n := by
    simpa [autom_zero] using congrFun (P.Fadd_shift h.siegel hD z w n 0) q

lemma Good.add_right_section (h : P.Good τ) (hD : 2 ≤ D) (z q) :
    P.Section τ D (fun w => P.Fadd τ D z w q) where
  analytic w := (h.analytic_Fadd D q (z, w)).comp (analyticAt_const.prod analyticAt_id)
  shift w m := by
    simpa [autom_zero] using congrFun (P.Fadd_shift h.siegel hD z w 0 m) q

/-! ## Torsion samples

If a collection of torsion points detects sections in degree D, it continues
to do so near the parameter. Otherwise pass counterexamples to a limit
by normalization and Montel compactness.
-/

/-- Torsion sample oracle for automorphic functions. -/
def Detects (P : Power g) (τ : Mat g) (D : ℕ) (S : Finset (Rational g)) : Prop :=
  ∀ f, P.Section τ D f → (∀ x ∈ S, f (tors τ x) = 0) → ∀ z, f z = 0

lemma exists_max (h : IsSiegel τ) {u : Vec g → ℝ} (hu : Continuous u)
    (hp : ∀ z n, u (z + per τ n) = u z) :
    ∃ r ∈ cell g, ∀ z, u z ≤ u (WReal τ r) := by
  obtain ⟨r, hr, hm⟩ := isCompact_cell.exists_isMaxOn
    (Set.nonempty_Icc.mpr (fun _ => zero_le_one)) (hu.comp h.WEquiv.continuous).continuousOn
  refine ⟨r, hr, fun z => ?_⟩
  obtain ⟨n, x, hx, e⟩ := vec_shift_cell h z
  rw [← hp z n, e]
  exact hm hx

lemma Good.continuous_F (h : P.Good τ) : Continuous (P.F τ) :=
  continuous_iff_continuousAt.mpr fun z => (h.analytic_F z).continuousAt

variable {S : Finset (Rational g)}

private lemma normalized (h : P.Good τ) (hn : ¬ P.Detects τ D S) :
    ∃ f, P.Section τ D f ∧ (∀ x ∈ S, f (tors τ x) = 0) ∧
      (∀ z, ‖f z‖ ≤ ‖P.F τ z‖ ^ D) ∧
      ∃ r ∈ cell g, ‖f (WReal τ r)‖ = ‖P.F τ (WReal τ r)‖ ^ D := by
  unfold Detects at hn
  push Not at hn
  obtain ⟨f, hf, he, z, hz⟩ := hn
  let u y := ‖f y‖ / ‖P.F τ y‖ ^ D
  have hp y := pow_pos (norm_pos_iff.mpr (h.F_ne y)) D
  have hu : Continuous u :=
    hf.continuous.norm.div (h.continuous_F.norm.pow D) (fun y => (hp y).ne')
  obtain ⟨r, hr, hm⟩ := exists_max h.siegel hu (by
    intro y n
    unfold u
    rw [hf.shift, P.F_add_per h.siegel, norm_mul, norm_pow, norm_smul, mul_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (P.autom_ne _ _ _))))
  let c := u (WReal τ r)
  have hc : 0 < c := lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hz) (hp z)) (hm z)
  refine ⟨_, hf.const_mul (c : ℂ)⁻¹, fun x hx => by rw [he x hx, mul_zero], ?_, r, hr, ?_⟩
  · intro y
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc]
    exact (div_le_iff₀ (hp y)).mp (hm y)
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le,
      inv_mul_eq_iff_eq_mul₀ hc.ne', ← div_eq_iff (hp _).ne']

/-- Stability of a detecting system of torsion points. -/
theorem Detects.eventually (hd : P.Detects τ D S) (h : P.Good τ) :
    ∀ᶠ t in 𝓝 τ, P.Good t → P.Detects t D S := by
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  let U : Filter (Mat g) := u
  have ht : Tendsto id U (𝓝 τ) := tendsto_id'.mpr hu
  change ∀ᶠ t : Mat g in u, P.Good t → P.Detects t D S
  by_contra! hn
  obtain ⟨f, hf⟩ := (hn.mono fun t h => normalized h.1 h.2).choice
  let L (z : Vec g) := limUnder U fun t => f t z
  have hF (z) := (h.analytic_uncurry z).continuousAt
  have hb (z) : ∃ C, ∀ᶠ p in U ×ˢ 𝓝 z, DifferentiableAt ℂ (f p.1) p.2 ∧ ‖f p.1 p.2‖ ≤ C := by
    obtain ⟨C, hc⟩ := exists_gt (‖P.F τ z‖ ^ D)
    refine ⟨C, ?_⟩
    have hlt := ((hF z).norm.pow D).eventually (gt_mem_nhds hc)
    rw [nhds_prod_eq] at hlt
    filter_upwards [hlt.filter_mono (Filter.prod_mono hu le_rfl), tendsto_fst.eventually hf]
      with p hp he using ⟨(he.1.analytic p.2).differentiableAt, (he.2.2.1 p.2).trans hp.le⟩
  have hl {z} {v} (hv : Tendsto v U (𝓝 z)) :
      Tendsto (fun t => f t (v t)) U (𝓝 (L z)) := by
    have := (Analytic.tendsto_ultralim (hb z).choose_spec).comp (tendsto_id.prodMk hv)
    exact this
  have hh (q : Coord g) : Tendsto (fun t => WReal t q) U (𝓝 (WReal τ q)) := by
    have := WReal_continuous.continuousAt.tendsto.comp
      (ht.prodMk_nhds (tendsto_const_nhds (x := q)))
    exact this
  have zero : ∀ z, L z = 0 := by
    refine hd L ⟨fun z => Analytic.analyticAt_ultralim (hb z).choose_spec, fun z n => ?_⟩ (fun x hx => ?_)
    · have hz : Tendsto (fun _ => z) U (𝓝 z) := tendsto_const_nhds
      have ha := (P.autom_continuous n).continuousAt.tendsto.comp (ht.prodMk_nhds hz)
      exact tendsto_nhds_unique_of_eventuallyEq (hl (hz.add (hh (int n))))
        ((ha.pow D).mul (hl hz)) (hf.mono fun t h => h.1.shift z n)
    · exact tendsto_nhds_unique_of_eventuallyEq (hl (hh (rat x)))
        tendsto_const_nhds (hf.mono fun t h => h.2.1 x hx)
  obtain ⟨r, hr⟩ := (hf.mono fun t h => h.2.2.2).choice
  have hr0 : ∀ᶠ t in U, r t ∈ cell g := hr.mono fun _ => And.left
  obtain ⟨p, _, hp⟩ := isCompact_cell.ultrafilter_le_nhds' (u.map r) hr0
  change Tendsto r U (𝓝 p) at hp
  have hz := WReal_continuous.continuousAt.tendsto.comp (ht.prodMk_nhds hp)
  have eq := tendsto_nhds_unique_of_eventuallyEq (hl hz).norm
    (((hF _).tendsto.comp (ht.prodMk_nhds hz)).norm.pow D) (hr.mono fun _ => And.right)
  rw [zero, norm_zero] at eq
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (h.F_ne _)) eq.symm

/-! ## Interpolation -/

/-- Lagrange basis of sections (allowing a common denominator). -/
structure Lagrange (P : Power g) (τ : Mat g) (D : ℕ) (S : Finset (Rational g)) (c : ℂ)
    (p : S → Vec g → ℂ) : Prop where
  good : P.Good τ
  detects : P.Detects τ D S
  isSection : ∀ x, P.Section τ D (p x)
  delta (x y : S) : P.gauge τ y ^ D * p x (tors τ y) = if x = y then c else 0

variable {c : ℂ} {p : S → Vec g → ℂ}

theorem Lagrange.interpolate (L : P.Lagrange τ D S c p)
    (hf : P.Section τ D f)
    (v : S → ℂ) (hv : ∀ x : S, P.gauge τ x ^ D * f (tors τ x) = v x) (z) :
    ∑ x, v x * p x z = c * f z := by
  apply sub_eq_zero.mp
  refine L.detects (fun z => (∑ x, v x * p x z) - c * f z)
    ((Section.sum fun x _ => (L.isSection x).const_mul (v x)).sub (hf.const_mul c)) ?_ z
  suffices ∀ y : S, (∑ x, v x * p x (tors τ y)) - c * f (tors τ y) = 0 from
    fun y hy => this ⟨y, hy⟩
  intro y
  apply sub_eq_zero.mpr
  apply mul_left_cancel₀ (pow_ne_zero D (P.gauge_ne τ y))
  rw [Finset.mul_sum, mul_left_comm _ c, hv]
  simp_rw [mul_left_comm (P.gauge τ y ^ D), L.delta]
  simp [mul_comm]

/-- The squared-degree multiplication formula in a Lagrange basis. -/
lemma Lagrange.mult (k : ℕ) (L : P.Lagrange τ (k ^ 2) S c p) (a : P.K) (z) :
    ∑ x : S, P.G τ (k • x.val) a * p x z = c * P.F τ (k • z) a :=
  L.interpolate (L.good.mult_section k a) _ (fun x => by
    rw [P.G_eq L.good.siegel, map_nsmul, P.gauge_nsmul]; rfl) z

/-- Addition formula via torsion interpolation in bidegree (D, D). -/
lemma Lagrange.add (L : P.Lagrange τ D S c p) (hD : 2 ≤ D) (q : P.Output) (z w) :
    ∑ x : S, ∑ y : S, P.Gadd τ D x y q * (p x z * p y w) = c ^ 2 * P.Fadd τ D z w q := by
  let v (x : S) y := P.gauge τ x ^ D * P.Fadd τ D (tors τ x) y q
  have he (x : S) : ∑ y : S, P.Gadd τ D x y q * p y w = c * v x w :=
    L.interpolate ((L.good.add_right_section hD _ _).const_mul _) _ (fun y => by
      rw [P.Gadd_eq L.good.siegel hD, Pi.smul_apply, smul_eq_mul]; ring) w
  rw [sq, mul_assoc, ← L.interpolate (L.good.add_left_section hD w q) (fun x => v x w)
    (fun _ => rfl) z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc c, ← he, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Power
end OAI.NumberTheory.Transcendence.Theta
