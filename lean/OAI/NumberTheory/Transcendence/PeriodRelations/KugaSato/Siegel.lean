module

import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex

public import OAI.NumberTheory.Transcendence.PeriodRelations.KugaSato.Smoothing
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theta
import Mathlib.NumberTheory.ModularForms.Discriminant

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.KugaSato.Siegel

open MixedTate.Elliptic UpperHalfPlane Filter Topology
open scoped Classical

open ModularGroup MatrixGroups
open Poch

/-- Product of two Pochhammer tails. -/
def tails (q u : ℂ) : ℂ := P q u * P q (q / u)

/-- Integer exponents. -/
def A (c : ℕ) := (c^2 - 1) / 12

def B (c : ℕ) := (c^2 - c) / 2

/-- Smoothed theta product, with the sign fixed for exact distribution also at 2. -/
def smooth (c : ℕ) (q u : ℂ) :=
  q ^ A c / (-u)^B c * tails q u ^ (c^2) / tails q (u ^ c)

/-- Smoothing on the complex Tate curve. -/
def g (c : ℕ) (τ z : ℂ) := smooth c (ex τ) (ex z)

/-- Jacobi inversion for theta normalized at zero. -/
theorem theta_S (τ : ℍ) (z : ℂ) :
    theta (ModularGroup.S • τ : ℍ) (z / τ) =
      ex (z ^ 2 / (2*τ)) * theta τ z / τ := by
  set σ := ModularGroup.S • τ
  have hσ : (σ:ℂ) = -(τ:ℂ)⁻¹ := by rw [show σ = ModularGroup.S • τ from rfl, modular_S_smul]; exact inv_neg
  let a (w : ℂ) := w ^ 2 / (2*τ)
  let H (w : ℂ) := ((τ:ℂ) * theta σ (w / τ)) / (ex (a w) * theta τ w)
  have ht := τ.ne_zero
  have p1 : Per H 1 := by
    rw [← neg_neg (1:ℂ)]
    apply Per.neg
    apply Per.of_periodic
    intro w
    have e : theta τ (w + -1) = -theta τ w := by
      rw [← neg_neg (theta τ (w + -1)), ← theta_one]
      simp
    dsimp [H]
    rw [show (w + -1)/τ = w/τ + σ by rw [hσ]; ring, theta_tau, e,
      show a (w + -1) = (-((σ:ℂ)/2) - w/τ) + a w by dsimp [a]; rw [hσ]; ring, ex_add]
    rw [← mul_assoc, mul_comm (τ:ℂ), mul_assoc, mul_neg, mul_assoc, ← neg_mul]
    exact mul_div_mul_left _ _ (neg_ne_zero.mpr (ex_ne _))

  have p2 : Per H τ := by
    apply Per.of_periodic
    intro w
    dsimp [H]
    rw [add_div, div_self ht, theta_one, theta_tau]
    have e : a (w + τ) + (-((τ:ℂ)/2)-w) = a w := by
      dsimp [a]; field_simp; ring
    rw [← mul_assoc, mul_neg (ex _), ← ex_add, e]
    simp
  have aa (w) : AnalyticAt ℂ (fun v => ex (a v)) w :=
    (ex_ana _).comp (by dsimp [a]; fun_prop)
  let H0 (w : ℂ) := thetaUnit σ (w/τ) / (ex (a w) * thetaUnit τ w)
  have H0a : AnalyticAt ℂ H0 0 := by
    have : AnalyticAt ℂ (thetaUnit σ) ((0:ℂ)/τ) := by
      rw [zero_div]; exact (joint_thetaUnit σ).slice
    exact (this.comp (f := fun w : ℂ => w/τ) (by fun_prop)).div ((aa _).mul (joint_thetaUnit τ).slice)
      (by simp [thetaUnit_zero])
  have H0eq : H =ᶠ[𝓝[≠] 0] H0 := by
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    dsimp [H, H0]
    rw [theta_factor, theta_factor, ← mul_assoc, mul_div_cancel₀ _ ht,
      mul_left_comm (ex _), mul_div_mul_left _ _ hw]
  have Ha (w) (hw : w ∉ lat τ) : AnalyticAt ℂ H w :=
    (analyticAt_const.mul ((joint_theta _ _).slice.comp (by fun_prop))).div
      ((aa _).mul (joint_theta _ _).slice) (mul_ne_zero (ex_ne _) (theta_ne hw))
  have Hex := ext_lattice (L := stdPair τ) p2 p1 ⟨_, H0a, H0eq⟩
    (fun w hw => ExtHol.analytic (Ha w hw))
  by_cases hz : z ∈ lat τ
  · have e : z/τ ∈ lat σ := by
      have := std_scale ModularGroup.S τ
      rw [denom_S] at this
      exact (this.mem _).mp (by rwa [mul_div_cancel₀ _ ht])
    rw [(theta_zero_iff _ _).mpr hz, (theta_zero_iff _ _).mpr e]
    simp
  · have E : H z = 1 := by
      rw [← fill_apply (Ha z hz).continuousAt, elliptic_const (stdPair τ) p2 p1 Hex z 0,
        fill_of_eq H0a.continuousAt H0eq]
      simp [H0, thetaUnit_zero, a]
    rw [eq_div_iff ht, mul_comm]
    exact (div_eq_one_iff_eq (mul_ne_zero (ex_ne _) (theta_ne hz))).mp E

variable {c : ℕ}

lemma A_spec (hc : c.Coprime 6) : 12 * A c + 1 = c ^ 2 := by
  have hm : c ^ 2 % 12 = 1 := by
    rw [Nat.pow_mod]
    have he : (c % 12).Coprime 6 := by
      change Nat.gcd (c % 12) 6 = 1
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod_of_dvd c (by decide : 6 ∣ 12),
        ← Nat.gcd_rec, Nat.gcd_comm]
      exact hc
    have hl := Nat.mod_lt c (by decide : 0 < 12)
    generalize (c % 12) = z at *
    revert he
    interval_cases z <;> decide
  unfold A; omega

lemma B_spec (c : ℕ) : 2 * B c + c = c ^ 2 := by
  have hm : c ^ 2 % 2 = c % 2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one c with h|h <;> simp [h]
  have : c ≤ c^2 := Nat.le_self_pow (by decide) _
  unfold B; omega

open ModularForm
local notation "ω" => tatePeriod

private def Dfac (τ : ℍ) : ℂ := -ω * P (ex τ) (ex τ)^2

private theorem tails_ex (τ : ℍ) (z : ℂ) :
    tails (ex τ) (ex z) = Dfac τ * ex (z/2) * theta τ z := by
  unfold theta Dfac tails
  rw [ex_sub, ex_neg]
  have := P_diagne τ
  field_simp

private theorem discr (τ : ℍ) :
    ex τ * Dfac τ ^ 12 = (-ω)^12 * discriminant τ := by
  suffices h : discriminant τ = ex τ * P (ex τ) (ex τ) ^ 24 by
    rw [h]; unfold Dfac; ring
  refine Eq.trans (discriminant_eq_q_prod τ) (congrArg₂ _ ?_ ?_)
  · simpa using (ex_q 1 τ).symm
  · have e := ((P_prod (ex_lt τ) (ex τ)).pow 24).tprod_eq
    rw [← e]
    refine tprod_congr fun i => ?_
    rw [eta_q_eq_pow, pow_succ' _ i]
    rfl

private theorem g_theta (hc : c.Coprime 6) (τ : ℍ) (z : ℂ) :
    g c τ z =
      ((-ω)^12 * discriminant τ) ^ A c / (-1)^B c *
        theta τ z ^ (c^2) / theta τ (c*z) := by
  have e : ex (z/2) ^ (c^2) = ex z ^ B c * ex (c*z/2) := by
    rw [← B_spec, ← ex_nat, ← ex_nat, ← ex_add]
    push_cast
    congr 1; ring
  have d : Dfac τ ^ (c^2) = (Dfac τ^12)^A c * Dfac τ := by
    rw [← A_spec hc, pow_succ, pow_mul]
  unfold g smooth
  rw [← ex_nat c z, tails_ex, tails_ex, ← discr, mul_pow (_ * _), mul_pow (Dfac _), e, d,
      show -(ex z) = -1 * ex z by ring, mul_pow (-1:ℂ), mul_pow (ex τ)]
  have : Dfac τ ≠ 0 := theta_den τ
  field_simp

theorem g_S (hc : c.Coprime 6) (τ : ℍ) (z : ℂ) :
    g c (ModularGroup.S • τ : ℍ) (z/τ) = g c τ z := by
  have Δ : discriminant (ModularGroup.S • τ) = (τ:ℂ)^12 * discriminant τ := by
    have e := (slash_action_eq'_iff ..).mp (congrFun discriminant_S_invariant τ)
    rw [← denom_SL, denom_S] at e
    exact e
  rw [g_theta hc, g_theta hc, theta_S, show (c:ℂ)*(z/τ)=c*z/τ by ring, theta_S, Δ,
    mul_left_comm ((-ω)^12), mul_pow, div_pow, mul_pow (ex _)]
  rw [← ex_nat, show (↑(c^2 : ℕ):ℂ) * (z^2 / (2*τ)) = (c*z)^2 / (2*τ) by push_cast; ring,
    ← A_spec hc, pow_succ (τ:ℂ) (12 * A c), pow_mul (τ:ℂ)]
  field_simp [τ.ne_zero]

lemma g_period_one (c : ℕ) (τ z : ℂ) : g c τ (z+1) = g c τ z := by
  simp [g, ex_add]

lemma g_period_tau (hc : c.Coprime 6) (τ : ℍ) (z : ℂ) : g c τ (z+τ) = g c τ z := by
  rw [← g_S hc, add_div, div_self τ.ne_zero, g_period_one, g_S hc]

theorem g_period (hc : c.Coprime 6) {τ : ℍ} {z w : ℂ} (e : z - w ∈ lat τ) :
    g c τ z = g c τ w := by
  have p : Function.Periodic (g c τ) (z - w) := by
    obtain ⟨a, b, h⟩ := mem_lat.mp e
    rw [← h]
    simpa using ((Function.Periodic.zsmul (g_period_tau hc τ) a).add_period
      (Function.Periodic.zsmul (g_period_one c τ) b))
  simpa using p w

theorem g_modular (hc : c.Coprime 6) (γ : SL(2, ℤ)) :
    ∀ (τ : ℍ) (z : ℂ), g c (γ • τ : ℍ) (z / denom γ τ) = g c τ z := by
  have cm (γ δ : SL(2, ℤ)) (τ : ℍ) : denom (γ*δ : SL(2, ℤ)) τ =
      denom δ τ * denom γ (δ • τ : ℍ) := by
    rw [map_mul, map_mul, denom_cocycle_σ, mul_comm]
    simp [UpperHalfPlane.σ]
  have one (τ : ℍ) : denom (1 : SL(2, ℤ)) τ = 1 := by rw [denom_SL]; simp
  have : γ ∈ Subgroup.closure {ModularGroup.S, T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction this using Subgroup.closure_induction with
  | mem γ h =>
    intro τ z
    rcases h with rfl|(_|_)
    · rw [denom_S, g_S hc]
    · rw [show denom T τ = 1 by rw [denom_SL]; simp [T], modular_T_smul]
      simp [g, ex_add]
  | one => intro τ z; rw [one_smul, one, div_one]

  | mul γ δ _ _ hg hd =>
    intro τ z
    rw [mul_smul, cm, ← div_div, hg, hd]
  | inv γ _ hg =>
    intro τ z
    rw [← hg, smul_inv_smul, div_div, ← cm, mul_inv_cancel, one, div_one]

theorem tails_ne {τ : ℍ} {z : ℂ} (h : z ∉ lat τ) : tails (ex τ) (ex z) ≠ 0 := by
  rw [tails_ex]
  exact mul_ne_zero (mul_ne_zero (theta_den _) (ex_ne _)) (theta_ne h)

theorem g_ne {τ : ℍ} {z : ℂ} (h : c*z ∉ lat τ) : g c τ z ≠ 0 := by
  have h' : z ∉ lat τ := fun hz => h (by simpa using (lat τ).smul_mem c hz)
  unfold g smooth
  rw [← ex_nat c z]
  simp [tails_ne h, tails_ne h']

lemma tails_joint {q u : ℂ} (hq : ‖q‖ < 1) (hu : u ≠ 0) : Joint tails q u :=
  (P_joint hq u).ana.mul ((P_joint hq _).comp analyticAt_fst
    (analyticAt_fst.div analyticAt_snd hu))

theorem g_joint {τ : ℍ} {z : ℂ} (h : c*z ∉ lat τ) : Joint (g c) τ z := by
  have t : Joint (fun τ z => tails (ex τ) (ex z)) τ z :=
    (tails_joint (ex_lt τ) (ex_ne z)).comp ((ex_ana _).comp analyticAt_fst)
      ((ex_ana _).comp analyticAt_snd)
  unfold Joint g smooth
  apply AnalyticAt.div
  · apply AnalyticAt.mul _ (t.ana.pow _)
    exact (((ex_ana _).comp analyticAt_fst).pow _).div
      (((ex_ana _).comp analyticAt_snd).neg.pow _) (by simp)
  · exact (tails_joint (ex_lt τ) (pow_ne_zero _ (ex_ne z))).comp
      ((ex_ana _).comp analyticAt_fst) (((ex_ana _).comp analyticAt_snd).pow _)
  · simpa [← ex_nat] using tails_ne h

/-! ### Distribution -/

variable {n : ℕ} {ζ : ℂ}

open Finset Polynomial

private lemma cdiff (hn : 0 < n) (h : IsPrimitiveRoot ζ n) (a b : ℂ) :
    ∏ i ∈ range n, (a - ζ ^ i * b) = a ^ n - b ^ n := by
  simpa [eval_prod] using
    (congrArg (eval a) (X_pow_sub_C_eq_prod h (α := b) hn rfl).symm)

private lemma tails_dist (hn : 0 < n) (h : IsPrimitiveRoot ζ n)
    {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    ∏ i ∈ range n, tails q (ζ ^ i * u) = tails (q ^ n) (u ^ n) := by
  have d (ξ : ℂ) (hξ : IsPrimitiveRoot ξ n) (x : ℂ) :
      ∏ i ∈ range n, P q (ξ ^ i * x) = P (q ^ n) (x ^ n) := by
    have hq' : ‖q^n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (by positivity) hq hn.ne'
    refine (hasProd_prod (s := range n) (fun i _ => P_prod hq (ξ ^ i * x))).unique ?_
    simp_rw [mul_assoc, cdiff hn hξ, one_pow, mul_pow, pow_right_comm q _ n]
    exact P_prod hq' _
  unfold tails
  have e (i : ℕ) : q/(ζ ^ i * u) = ζ⁻¹ ^ i * (q/u) := by
    rw [inv_pow]; simp only [div_eq_mul_inv, mul_inv]; ring
  simp_rw [prod_mul_distrib, e, d ζ h, d ζ⁻¹ h.inv, div_pow]

private lemma smooth_dist (hn : 0 < n) (h : IsPrimitiveRoot ζ n) (cn : c.Coprime n)
    {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    ∏ i ∈ range n, smooth c q (ζ ^ i * u) = smooth c (q ^ n) (u ^ n) := by
  have e : ∏ i ∈ range n, -(ζ ^ i * u) = -(u ^ n) := by
    simpa [hn.ne'] using cdiff hn h 0 u
  unfold smooth
  rw [prod_div_distrib, prod_mul_distrib, prod_div_distrib, prod_const, card_range, prod_pow, prod_pow,
    e, tails_dist hn h hq, pow_right_comm q _ n]
  simp_rw [mul_pow (_ ^ _) u, pow_right_comm ζ _ c]
  rw [tails_dist hn (h.pow_of_coprime c cn) hq, pow_right_comm u c]

private lemma hori (hn : 0 < n) (cn : c.Coprime n) (τ : ℍ) (z : ℂ) :
    ∏ i ∈ range n, g c τ ((i+z)/n) = g c ((n:ℂ)*τ) z := by
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : IsPrimitiveRoot (ex (1/n)) n := by
    unfold ex; rw [← mul_div_assoc, mul_one]
    exact Complex.isPrimitiveRoot_exp n hn.ne'
  have e (i : ℕ) : ex ((i+z)/n) = ex (1/n) ^ i * ex (z/n) := by
    rw [← ex_nat, ← ex_add]
    congr 1; ring
  unfold g
  simp_rw [e]
  rw [smooth_dist hn h cn (ex_lt τ), ← ex_nat, ← ex_nat, mul_div_cancel₀ _ hn0]

/-- Full distribution, with no root-of-unity ambiguity even at 2. -/
theorem distribution (hn : 0 < n) (hc : c.Coprime 6) (cn : c.Coprime n)
    (τ : ℍ) (z : ℂ) :
    ∏ i ∈ range n, ∏ j ∈ range n, g c τ ((j+(i*τ+z))/n) = g c τ z := by
  simp_rw [hori hn cn]
  let σ : ℍ := ⟨n*τ, by simpa using mul_pos (show (0:ℝ) < n by exact_mod_cast hn) τ.2⟩
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht := τ.ne_zero
  have e (i : ℕ) : g c ((n:ℂ)*τ) (i*τ+z) =
      g c (ModularGroup.S • σ : ℍ) ((i+z/τ)/n) := by
    rw [show (i+z/τ)/n = (i*τ+z)/σ by change _ = _ / ((n:ℂ)*τ); field_simp, g_S hc]
  have es : (n:ℂ) * (ModularGroup.S • σ : ℍ) = (ModularGroup.S • τ : ℍ) := by
    rw [modular_S_smul, modular_S_smul]
    change (n:ℂ) * (-((n:ℂ)*τ))⁻¹ = (-(τ:ℂ))⁻¹
    field_simp
  simp_rw [e]
  rw [hori hn cn, es, g_S hc]

/-! ### Analytic coordinates -/

/-- Torus argument of a marking in the basis τ, 1. -/
def arg {N : ℕ} (q : Fin 2 → ZMod N) (τ : ℂ) :=
  ((q 0).val * τ + (q 1).val) / N

/-- Value of a smoothed Siegel unit. -/
def val (c : ℕ) {N : ℕ} (q : Fin 2 → ZMod N) (τ : ℂ) :=
  g c τ (arg q τ)

variable {N : ℕ} [NeZero N] {q : Fin 2 → ZMod N}

lemma val_lift (hc : c.Coprime 6) {a b : ℤ} (ha : (a : ZMod N) = q 0)
    (hb : (b : ZMod N) = q 1) (τ : ℍ) :
    val c q τ = g c τ ((a*τ+b)/N) := by
  have d (z : ℤ) : (N:ℤ) ∣ ((z : ZMod N).val:ℤ) - z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨u, hu⟩ := d a
  obtain ⟨v, hv⟩ := d b
  apply g_period hc
  unfold arg
  rw [← ha, ← hb]
  apply mem_lat.mpr
  refine ⟨u, v, ?_⟩
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hu' := congrArg (Int.cast : ℤ → ℂ) hu
  have hv' := congrArg (Int.cast : ℤ → ℂ) hv
  push_cast at hu' hv'
  field_simp
  linear_combination -(τ:ℂ) * hu' - hv'

lemma safe (hc : Smooths c N) (hq : q ≠ 0) (τ : ℍ) : c*arg q τ ∉ lat τ := by
  have h : (N:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have e := tors_mem τ ((c:ℤ) * (q 0).val) ((c:ℤ) * (q 1).val) N h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at e
  unfold arg
  rw [← mul_div_assoc, mul_add, ← mul_assoc, e]
  have hu : IsUnit (c : ZMod N) := (ZMod.unitOfCoprime _ hc.coprime).isUnit
  rintro ⟨h₀, h₁⟩
  apply hq
  ext i
  fin_cases i
  · exact (hu.mul_right_eq_zero).mp h₀
  · exact (hu.mul_right_eq_zero).mp h₁

lemma val_ne (hc : Smooths c N) (hq : q ≠ 0) (τ : ℍ) : val c q τ ≠ 0 :=
  g_ne (safe hc hq τ)

lemma val_analytic (hc : Smooths c N) (hq : q ≠ 0) (τ : ℍ) :
    AnalyticAt ℂ (val c q) τ := by
  apply (g_joint (safe hc hq τ)).comp analyticAt_id
  unfold arg; fun_prop

open Matrix in
theorem val_modular (hc : c.Coprime 6) (q : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (τ : ℍ) :
    val c q (γ • τ : ℍ) = val c (q ᵥ* (γ.val.map (Int.castRingHom _))) τ := by
  let v := fun i => ((q i).val : ℤ)
  have hv (i) : (v i : ZMod N) = q i := by simp [v]
  have e (i) : ((v ᵥ* γ.val) i : ZMod N) = (q ᵥ* (γ.val.map (Int.castRingHom _))) i := by
    simp [vecMul, dotProduct, hv]
  rw [val_lift hc (hv _) (hv _), val_lift hc (e _) (e _),
    ← g_modular hc γ τ, ← denom_linv, div_right_comm, mul_div_cancel_left₀ _ (denom_ne_zero _ _)]

/-- Smoothed first Bernoulli combination. -/
def J (c N r : ℕ) : ℤ :=
  c * (↑(c*r/N : ℕ) : ℤ) - B c
