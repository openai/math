module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Slash
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Primitives of weight-two cusp forms and period symbols

For `Global 2 f`, an arbitrary congruence-level cusp form,
we integrate 2πi f (zero constant term at infinity) to get
`ePrimitive f`. This is linear, with any-width disk formula.
Change of variable gives a cocycle, also linear in f.
-/

@[expose] public section
noncomputable section

open UpperHalfPlane Function.Periodic ModularForm
open CongruenceSubgroup Metric Filter Topology
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

local notation "τ" => (2 * (Real.pi : ℂ) * Complex.I)
local notation "k" => (2:ℤ)

variable {f g : ℍ → ℂ} {N w : ℕ}

/-! ### Disk at a cusp -/

/-- Positive integral width usable for q-expansion. -/
structure WidthOk (f : ℍ → ℂ) (w : ℕ) : Prop where
  global : Global k f
  pos : 0 < w
  T : f ∣[k] (ModularGroup.T ^ w) = f

namespace WidthOk

theorem one [NeZero N] (f : Forms N) : WidthOk f 1 :=
  ⟨of_gamma1 f, one_pos, by exact invAt f _ (T_zpow_mem N 1)⟩

theorem T_mem_gamma (N : ℕ) : ModularGroup.T ^ N ∈ Γ(N) := by
  rw [← zpow_natCast, Gamma_mem, ModularGroup.coe_T_zpow]
  simp

theorem of_inv (hf : Global k f) (hin : InvAt k Γ(N) f) (hN : 0 < N) : WidthOk f N :=
  ⟨hf, hN, hin _ (T_mem_gamma _)⟩

theorem exists_width (hf : Global k f) : ∃ w, WidthOk f w := by
  obtain ⟨N, _, hin⟩ := hf.inv
  exact ⟨N, of_inv hf hin (NeZero.pos N)⟩

theorem vanishes (hf : Global k f) : IsZeroAtImInfty f := by
  obtain ⟨N, _, hin⟩ := hf.inv
  exact CuspFormClass.zero_at_infty (hf.bundle hin)

variable (h : WidthOk f w)
include h

theorem posR : 0 < (w : ℝ) := Nat.cast_pos.mpr h.pos

theorem periodic : Function.Periodic (f ∘ ofComplex) ((w : ℝ) : ℂ) := by
  intro z
  simp only [Complex.ofReal_natCast, Function.comp_apply]
  rcases le_or_gt z.im 0 with hz|hz
  · rw [ofComplex_apply_of_im_nonpos hz, ofComplex_apply_of_im_nonpos (by simp [hz])]
  let A := Umat w
  have e : (↑(toReal A • ofComplex z) : ℂ) = z + w := by
    rw [smul_U, ofComplex_apply_of_im_pos hz]
    simp
  rw [← e, ofComplex_apply, ← slash_U k f]
  have := h.T
  rw [← slash_qsl, ← zpow_natCast, qsl_T_zpow, Int.cast_natCast] at this
  exact congrFun this _

theorem coeff_zero : (qExpansion w f).coeff 0 = 0 := by
  simp [qExpansion_coeff, (vanishes h.global).cuspFunction_apply_zero h.posR]

theorem qsum (z : ℍ) :
    HasSum (fun n => (qExpansion w f).coeff n * qParam w z ^ n) (f z) :=
  hasSum_qExpansion h.posR h.periodic h.global.holo (vanishes h.global).isBoundedAtImInfty z

end WidthOk

def diskCoeff (w : ℕ) (f : ℍ → ℂ) (n : ℕ) : ℂ :=
  w * ((qExpansion w f).coeff n / n)

def diskPrim (w : ℕ) (f : ℍ → ℂ) (q : ℂ) : ℂ :=
  ∑' n, diskCoeff w f n * q^n

theorem diskPrim_zero (w : ℕ) (f : ℍ → ℂ) : diskPrim w f 0 = 0 := by
  simp [diskPrim, zero_pow_eq, diskCoeff]

namespace WidthOk

variable (h : WidthOk f w)
include h

theorem disk_sum {q : ℂ} (hq : q ∈ ball 0 1) :
    HasSum (fun n => diskCoeff w f n * q^n) (diskPrim w f q) := by
  have hs := (hasSum_qExpansion_of_norm_lt h.posR h.periodic h.global.holo
    (vanishes h.global).isBoundedAtImInfty (mem_ball_zero_iff.mp hq)).summable
  refine ((hs.mul_left (w : ℂ)).norm.of_norm_bounded (fun n => ?_)).hasSum
  rw [diskCoeff, smul_eq_mul, mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, norm_div,
    Complex.norm_natCast]
  rcases n with _ | n
  · rw [Nat.cast_zero, div_zero]; exact norm_nonneg _
  · exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_pos n)

theorem analytic : AnalyticOnNhd ℂ (diskPrim w f) (ball 0 1) :=
  analyticOnNhd_ball_of_hasSum (a := diskCoeff w f) (fun q hq => by simpa using h.disk_sum hq)

theorem taylor (n : ℕ) :
    (taylorSeries 0 (diskPrim w f)).coeff n = diskCoeff w f n :=
  coeff_taylorSeries_of_eventually_hasSum
    (Eventually.mono (ball_mem_nhds (0:ℂ) one_pos) (fun q hq => by simpa using h.disk_sum hq)) n

theorem q_mem (z : ℍ) : qParam w z ∈ ball 0 1 :=
  mem_ball_zero_iff.mpr (norm_qParam_lt_one h.posR z.im_pos)

theorem euler (z : ℍ) :
    qParam w z * deriv (diskPrim w f) (qParam w z) = w * f z := by
  have he : AnalyticOnNhd ℂ (fun q => q * deriv (diskPrim w f) q) (ball 0 1) :=
    fun q hq => analyticAt_id.mul (h.analytic q hq).deriv
  refine (hasSum_taylorSeries he.differentiableOn (h.q_mem z)).unique ?_
  refine ((h.qsum z).mul_left (w : ℂ)).congr_fun (fun n => ?_)
  rw [sub_zero, taylorSeries_fun_mul (f := fun q => q) analyticAt_id
      (h.analytic 0 (mem_ball_self one_pos)).deriv,
    taylorSeries_fun_id, taylorSeries_deriv, map_zero, add_zero, ← mul_assoc]
  congr 1
  rcases n with _ | n
  · rw [h.coeff_zero]; simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, h.taylor, diskCoeff]
    push_cast
    field_simp

end WidthOk

/-! ### Normalized primitives -/

theorem deriv_congr_upper {F G : ℂ → ℂ} {a : ℂ} {z : ℍ}
    (h : HasDerivAt F a z) (e : ∀ u : ℍ, G u = F u) : HasDerivAt G a z :=
  h.congr_of_eventuallyEq (mem_of_superset
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos) (fun _ hu => e ⟨_,hu⟩))

theorem derivQ (r : ℝ) (z : ℂ) :
    HasDerivAt (qParam r) (qParam r z * (τ / r)) z := by
  simpa [qParam] using! (((hasDerivAt_id' z).const_mul τ).div_const (r : ℂ)).cexp

structure IsPrimitive (f F : ℍ → ℂ) : Prop where
  deriv (z : ℍ) : HasDerivAt (F ∘ ofComplex) (τ * f z) z
  infinity : Tendsto F atImInfty (𝓝 0)

theorem WidthOk.isPrimitive (h : WidthOk f w) :
    IsPrimitive f (fun z => diskPrim w f (qParam w z)) where
  deriv z := by
    have e := (h.analytic _ (h.q_mem z)).differentiableAt.hasDerivAt.comp (z : ℂ) (derivQ w z)
    rw [← mul_assoc, mul_comm (deriv _ _), h.euler, mul_comm _ (f z), mul_assoc,
      Complex.ofReal_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h.pos.ne'), mul_comm (f z)] at e
    exact deriv_congr_upper e (fun u => by simp)
  infinity := by
    rw [← diskPrim_zero w f]
    exact (h.analytic 0 (mem_ball_self one_pos)).continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty h.posR)

theorem upper_preconnected : IsPreconnected upperHalfPlaneSet :=
  (convex_halfSpace_gt Complex.imCLM.isLinear 0).isPreconnected

theorem same_deriv_upper {F H d : ℍ → ℂ}
    (hf : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (d z) z)
    (hh : ∀ z : ℍ, HasDerivAt (H ∘ ofComplex) (d z) z)
    (x y : ℍ) : F x - H x = F y - H y := by
  let G := F ∘ ofComplex - H ∘ ofComplex
  have hd (z) (hz : z ∈ upperHalfPlaneSet) : HasDerivAt G 0 z :=
    sub_self (d ⟨z,hz⟩) ▸ (hf ⟨z,hz⟩).sub (hh ⟨z,hz⟩)
  have e := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero upper_preconnected
    (fun _ hz => (hd _ hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (hd _ hz).deriv) x.im_pos y.im_pos
  simpa [G] using e

namespace IsPrimitive

variable {F H : ℍ → ℂ}

theorem unique (hf : IsPrimitive f F) (hh : IsPrimitive f H) : F = H := by
  funext z
  rw [← sub_eq_zero]
  apply tendsto_nhds_unique (l := atImInfty) (f := fun y => F y - H y)
  · exact tendsto_const_nhds.congr (same_deriv_upper hf.deriv hh.deriv z)
  · simpa using hf.infinity.sub hh.infinity

theorem add (hf : IsPrimitive f F) (hg : IsPrimitive g H) : IsPrimitive (f+g) (F+H) where
  deriv z := by rw [Pi.add_apply, mul_add]; exact (hf.deriv z).add (hg.deriv z)
  infinity := by simpa using! hf.infinity.add hg.infinity

theorem smul (hf : IsPrimitive f F) (z : ℂ) : IsPrimitive (z • f) (z • F) where
  deriv x := by rw [Pi.smul_apply, mul_smul_comm]; exact (hf.deriv x).const_smul z
  infinity := by simpa using! hf.infinity.const_smul z

end IsPrimitive

theorem primitive_exists : ∃ L : (ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ), ∀ f, Global k f → IsPrimitive f (L f) := by
  let S : Submodule ℂ (ℍ → ℂ) :=
    { carrier := {f | Global k f}
      add_mem' := Global.add
      zero_mem' := Global.zero
      smul_mem' := fun _ _ hf => Global.smul hf _ }
  choose E hE using show ∀ f : S, ∃ F, IsPrimitive f.val F from by
    intro f
    obtain ⟨_, h⟩ := WidthOk.exists_width f.property
    exact ⟨_, h.isPrimitive⟩
  let l : S →ₗ[ℂ] (ℍ → ℂ) :=
    ⟨⟨E, fun _ _ => (hE _).unique ((hE _).add (hE _))⟩,
      fun _ _ => (hE _).unique ((hE _).smul _)⟩
  obtain ⟨L, e⟩ := l.exists_extend
  refine ⟨L, fun f hf => ?_⟩
  change IsPrimitive f ((L.comp S.subtype) ⟨f,hf⟩)
  rw [e]
  exact hE ⟨f,hf⟩

/-- Normalized primitive. Only specified on `Global 2`. -/
def ePrimitive : (ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ) :=
  primitive_exists.choose

theorem Global.primitive (hf : Global k f) : IsPrimitive f (ePrimitive f) :=
  primitive_exists.choose_spec f hf

theorem WidthOk.primitive (h : WidthOk f w) (z : ℍ) :
    ePrimitive f z = diskPrim w f (qParam w z) :=
  congrFun (h.global.primitive.unique h.isPrimitive) z

/-! ### Period cocycle -/

def eConst (A : G) (f : ℍ → ℂ) : ℂ :=
  ePrimitive f (toReal A • I) - ePrimitive (f ∣[k] A) I

variable {A B : G}

def jac (A : G) (z : ℍ) : ℂ :=
  A.det.val / (denom (toReal A) z)^2

theorem deriv_smul (hA : 0 < A.det.val) (z : ℍ) :
    HasDerivAt (fun x : ℂ => ((toReal A • ofComplex x : ℍ) : ℂ)) (jac A z) z := by
  have h : 0 < (toReal A).val.det := toReal_pos hA
  have e : (toReal A).val.det = (A.det.val : ℝ) := toReal_det _
  simpa only [e, Complex.ofReal_ratCast, jac] using (hasStrictDerivAt_smul h z).hasDerivAt

theorem slash_jac (hA : 0 < A.det.val) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] A) z = f (toReal A • z) * jac A z := by
  rw [rat_slash_apply hA]
  rw [jac, mul_assoc, show k - 1 = 1 from rfl, zpow_one, zpow_neg, div_eq_mul_inv]; rfl

namespace Global

theorem primitive_move (hf : Global k f) (hA : 0 < A.det.val) (z : ℍ) :
    ePrimitive f (toReal A • z) = ePrimitive (f ∣[k] A) z + eConst A f := by
  rw [add_comm, ← sub_eq_iff_eq_add]
  refine same_deriv_upper (F := fun z => ePrimitive f (toReal A • z)) ?_
    (hf.slash A).primitive.deriv z I
  intro x
  rw [slash_jac hA, ← mul_assoc]
  exact deriv_congr_upper (HasDerivAt.comp (x : ℂ) (by simp; exact hf.primitive.deriv _)
    (deriv_smul hA x)) (by simp)

theorem primitive_tendsto (hf : Global k f) (hA : 0 < A.det.val) :
    Tendsto (fun z => ePrimitive f (toReal A • z)) atImInfty (𝓝 (eConst A f)) := by
  simp_rw [hf.primitive_move hA]
  simpa using (hf.slash A).primitive.infinity.add_const (eConst A f)

theorem eConst_mul (hf : Global k f) (hA : 0 < A.det.val) (B : G) :
    eConst (A*B) f = eConst B (f ∣[k] A) + eConst A f := by
  rw [eConst, map_mul, mul_smul, hf.primitive_move hA, SlashAction.slash_mul, add_sub_right_comm]
  rfl

theorem eConst_upper (hf : Global k f) (hA : 0 < A.det.val) (e : A 1 0 = 0) :
    eConst A f = 0 :=
  tendsto_nhds_unique (hf.primitive_tendsto hA)
    (hf.primitive.infinity.comp (tendsto_smul_atImInfty (by rw [toReal_apply, e]; simp)))

theorem eConst_B (hf : Global k f) {a d : ℚ} (h : 0 < a*d) (b : ℚ) :
    eConst (Bmat a b d) f = 0 :=
  hf.eConst_upper (pos_B h b) (by simp [val_B h])

end Global

theorem pos_qsl (γ : SL(2, ℤ)) : 0 < (qsl γ).det.val := by rw [qsl_det]; exact one_pos

theorem qsl_smul (γ : SL(2, ℤ)) (z : ℍ) : toReal (qsl γ) • z = γ • z := by rw [toReal_qsl]; rfl

def symbol (γ : SL(2, ℤ)) : (ℍ → ℂ) →ₗ[ℂ] ℂ where
  toFun := eConst (qsl γ)
  map_add' f g := by simp [eConst, SlashAction.add_slash]; ring
  map_smul' c f := by
    simp [eConst, rat_smul_slash (pos_qsl γ), mul_sub]

theorem eConst_symbol (γ : SL(2, ℤ)) (f : ℍ → ℂ) : eConst (qsl γ) f = symbol γ f := rfl

theorem symbol_one (f : ℍ → ℂ) : symbol 1 f = 0 := by simp [← eConst_symbol, eConst, SlashAction.slash_one]

namespace Global

variable (hf : Global k f)
include hf

theorem move (γ : SL(2, ℤ)) (z : ℍ) :
    ePrimitive f (γ • z) = ePrimitive (f ∣[k] γ) z + symbol γ f := by
  rw [← qsl_smul, hf.primitive_move (pos_qsl _), slash_qsl, eConst_symbol]

theorem limit (γ : SL(2, ℤ)) :
    Tendsto (fun z => ePrimitive f (γ • z)) atImInfty (𝓝 (symbol γ f)) := by
  simpa only [qsl_smul, eConst_symbol] using hf.primitive_tendsto (pos_qsl γ)

theorem cocycle (γ δ : SL(2, ℤ)) :
    symbol (γ*δ) f = symbol δ (f ∣[k] γ) + symbol γ f := by
  rw [← eConst_symbol, map_mul, hf.eConst_mul (pos_qsl _), slash_qsl, eConst_symbol,
    eConst_symbol]

variable {Γ : Subgroup SL(2, ℤ)} (hin : InvAt k Γ f) {γ δ : SL(2, ℤ)}
include hin

theorem period (h : γ ∈ Γ) (z : ℍ) : ePrimitive f (γ • z) = ePrimitive f z + symbol γ f := by
  rw [hf.move, hin γ h]

theorem mul_period (h : γ ∈ Γ) (δ : SL(2, ℤ)) :
    symbol (γ*δ) f = symbol δ f + symbol γ f := by rw [hf.cocycle, hin γ h]

theorem pow_period (h : γ ∈ Γ) (n : ℕ) : symbol (γ^n) f = n * symbol γ f := by
  induction n with
  | zero => simp [symbol_one]
  | succ n ih => rw [pow_succ', hf.mul_period hin h, ih, Nat.cast_succ, add_one_mul]

theorem period_slash (hA : 0 < A.det.val) (hδ : δ ∈ Γ) (e : A * qsl γ = qsl δ * A) :
    symbol γ (f ∣[k] A) = symbol δ f := by
  have e' := congrArg (fun B => eConst B f) e
  rw [hf.eConst_mul hA, hf.eConst_mul (pos_qsl δ), hin.qsl_slash _ hδ,
    add_comm _ (eConst (qsl δ) f)] at e'
  exact add_right_cancel e'

/-- Period vanishes if γ stabilizes a cusp (given by δ). -/
theorem stabilizes (h : γ ∈ Γ) (δ : SL(2, ℤ)) (hc : (δ⁻¹ * (γ * δ)) 1 0 = 0) :
    symbol γ f = 0 := by
  have he : symbol (δ⁻¹ * (γ * δ)) (f ∣[k] δ) = 0 :=
    (hf.slash_SL δ).eConst_upper (pos_qsl _) (by rw [qsl_apply, hc, Int.cast_zero])
  have e := hf.cocycle δ (δ⁻¹ * (γ * δ))
  rw [he, zero_add, mul_inv_cancel_left, hf.mul_period hin h] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

end Global

/-! ### Eichler theory for newforms -/

namespace Newform

variable (f : Newform)

theorem global : Global k f := of_gamma1 f.form

theorem width : WidthOk f 1 := WidthOk.one f.form

private theorem term (z : ℂ) (d : ℕ) :
    f.a d / d * Complex.exp (τ * z * d) = diskCoeff 1 f d * qParam (1 : ℕ) z ^ d := by
  rw [mul_comm _ (d : ℂ), Complex.exp_nat_mul]
  simp [diskCoeff, qParam, a, coeff]

theorem eichler_disk (z : ℂ) : f.eichler z = diskPrim 1 f (qParam 1 z) := by
  simp [eichler, term, diskPrim]

theorem eichler_summable (z : ℍ) :
    Summable fun d : ℕ => f.a d / d * Complex.exp (τ * z * d) := by
  simp_rw [term]
  exact (f.width.disk_sum (f.width.q_mem z)).summable

theorem eichler_eq (z : ℍ) : f.eichler z = ePrimitive f z := by
  rw [eichler_disk, f.width.primitive, Nat.cast_one]

theorem period_eq {γ} (h : γ ∈ Gamma1 f.level) : f.period γ = symbol γ f := by
  rw [period, eichler_eq, eichler_eq, f.global.period (invAt _) h, add_sub_cancel_left]

theorem eichler_add_int (z : ℂ) (b : ℤ) : f.eichler (z+b) = f.eichler z := by
  simp [eichler_disk, qParam, mul_add, mul_comm _ (b : ℂ), Complex.exp_add]

open ModularGroup

private theorem pos (x : ℚ) : 0 < (Umat x * qsl S).det.val := by rw [det_mul_qsl]; exact pos_U x

theorem vertical (x : ℚ) :
    Tendsto (fun y : ℝ => f.eichler (x + y * Complex.I))
      (𝓝[>] 0) (𝓝 (eConst (Umat x * qsl S) f)) := by
  let z (y : ℝ) := ofComplex ((y : ℂ)⁻¹ * Complex.I)
  have e : ∀ᶠ y in 𝓝[>] (0 : ℝ), (z y : ℂ) = (y : ℂ)⁻¹ * Complex.I := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y := hy
    simp [z, ofComplex_apply_of_im_pos (show 0 < ((y : ℂ)⁻¹ * Complex.I).im by simpa)]
  have hz : Tendsto z (𝓝[>] 0) atImInfty := by
    refine tendsto_comap_iff.mpr (tendsto_inv_nhdsGT_zero.congr' ?_)
    filter_upwards [e] with y h
    change y⁻¹ = (z y : ℂ).im
    simp [h]
  refine ((f.global.primitive_tendsto (pos x)).comp hz).congr' ?_
  filter_upwards [e] with y h
  rw [Function.comp_apply, ← eichler_eq, map_mul, mul_smul, smul_U, qsl_smul, modular_S_smul,
    add_comm _ (x : ℂ)]
  simp [h, mul_comm Complex.I]

variable {M : ℕ} [NeZero M]

theorem cusp_limit (a : ℤ) :
    Tendsto (fun y : ℝ => f.eichler (a / (M : ℂ) + y * Complex.I))
      (𝓝[>] 0) (𝓝 (f.J (a : ZMod M))) := by
  let r := (a : ZMod M).val
  have h : Tendsto (fun y : ℝ => f.eichler (r / (M : ℂ) + y * Complex.I))
      (𝓝[>] 0) (𝓝 (f.J (a : ZMod M))) := by
    have h := f.vertical (r / (M : ℚ))
    push_cast at h
    unfold J
    rw [h.limUnder_eq]
    exact h
  have d : (M : ℤ) ∣ a - r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [r]
  obtain ⟨b, hb⟩ := d
  refine h.congr (fun y => ?_)
  rw [← f.eichler_add_int _ b, add_right_comm]
  have e : (a : ℂ) - r = M * (b : ℂ) := by exact_mod_cast hb
  rw [sub_eq_iff_eq_add'.mp e, add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M))]

open Matrix

set_option backward.isDefEq.respectTransparency false in
theorem J_symbol (a : ℤ) (γ : SL(2, ℤ))
    (e : (γ 0 0 : ℚ) = (a / (M : ℚ)) * (γ 1 0)) :
    f.J (a : ZMod M) = symbol γ f := by
  let x := a / (M : ℚ)
  let A := Umat x * qsl S
  let B := qsl S⁻¹ * (Umat (-x) * qsl γ)
  have hA : 0 < A.det.val := pos x
  have hB : 0 < B.det.val := by
    unfold B
    rw [← mul_assoc, det_mul_qsl, map_mul, Units.val_mul, det_U, mul_one]
    exact pos_qsl _
  have b0 : B 1 0 = 0 := by
    simp only [B, Units.val_mul, val_U, mul_apply, Fin.sum_univ_two, qsl_apply]
    simp [e, S, adjugate_fin_two, x]
  have h : A * B = qsl γ := by simp [A, B, U_neg, mul_assoc]
  rw [← eConst_symbol, ← h, f.global.eConst_mul hA,
    (f.global.slash A).eConst_upper hB b0, zero_add]
  exact tendsto_nhds_unique (f.cusp_limit a) (by simpa [A,x] using f.vertical x)

end Newform

theorem EichlerTheory.assemblyStep : EichlerTheory where
  summable f _ hz := f.eichler_summable ⟨_, hz⟩
  deriv f z := deriv_congr_upper (f.global.primitive.deriv z) (fun u => by simp [f.eichler_eq])
  infinity f := by simp_rw [f.eichler_eq]; exact f.global.primitive.infinity
  cusp f _ _ a := f.cusp_limit a

end OAI.NumberTheory.Transcendence.MixedTate.Modular
