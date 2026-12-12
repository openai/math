module

public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weierstrass
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.J
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-!
# Lattices on the upper half-plane; j uniformization

We relate homothety of the standard lattices to SL₂(ℤ) equivalence,
compute their invariants as modular forms, and deduce `JTheory`.
In particular every nonsingular complex short cubic is uniformized by ℘.
-/

@[expose] public section
noncomputable section

open UpperHalfPlane MatrixGroups PeriodPair Filter Topology

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

local notation "ω" => tatePeriod

variable {τ τ' : ℍ} {z t : ℂ}

lemma indep_real (τ : ℍ) {a b c d : ℝ}
    (e : a*(τ:ℂ) + b = c*(τ:ℂ) + d) : a = c ∧ b = d := by
  have e₁ := congrArg Complex.im e
  simp [τ.im_ne_zero] at e₁
  subst c
  simpa using e

def stdPair (τ : ℍ) : PeriodPair where
  ω₁ := τ
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b e
    exact indep_real τ (by simpa [Complex.real_smul] using e)

@[simp] lemma std_fst (τ : ℍ) : (stdPair τ).ω₁ = τ := rfl
@[simp] lemma std_snd (τ : ℍ) : (stdPair τ).ω₂ = 1 := rfl

/-- Standard lattice. -/
abbrev lat (τ : ℍ) : Submodule ℤ ℂ := (stdPair τ).lattice

lemma mem_lat : z ∈ lat τ ↔ ∃ a b : ℤ, a*(τ:ℂ) + b = z := by
  simp [lat, mem_lattice]

lemma tau_mem (τ : ℍ) : (τ : ℂ) ∈ lat τ := (stdPair τ).ω₁_mem_lattice

lemma one_lat (τ : ℍ) : (1 : ℂ) ∈ lat τ := (stdPair τ).ω₂_mem_lattice

lemma indep_int (τ : ℍ) {a b c d : ℤ}
    (e : a*(τ:ℂ) + b = c*(τ:ℂ) + d) : a = c ∧ b = d := by
  have h : (a : ℝ) = c ∧ (b : ℝ) = d := indep_real τ (by simpa)
  exact_mod_cast h

lemma indep_rat (τ : ℍ) {a b c d : ℚ}
    (e : a*(τ:ℂ) + b = c*(τ:ℂ) + d) : a = c ∧ b = d := by
  have h : (a : ℝ) = c ∧ (b : ℝ) = d := indep_real τ (by simpa)
  exact_mod_cast h

def latEquiv (τ : ℍ) : (Fin 2 → ℤ) ≃ lat τ :=
  (finTwoArrowEquiv ℤ).trans (stdPair τ).latticeEquivProd.symm.toEquiv

lemma latEquiv_apply (τ : ℍ) (v : Fin 2 → ℤ) :
    (latEquiv τ v : ℂ) = v 0 * (τ:ℂ) + v 1 := by
  simpa using! (stdPair τ).latticeEquiv_symm_apply (v 0, v 1)

lemma tors_mem (τ : ℍ) (a b n : ℤ) (hn : n ≠ 0) :
    (a*(τ:ℂ) + b) / n ∈ lat τ ↔ n ∣ a ∧ n ∣ b := by
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [mem_lat]
  constructor
  · rintro ⟨u,v,e⟩
    have : a = n*u ∧ b = n*v := by
      apply indep_int τ
      push_cast
      linear_combination (div_eq_iff h).mp e.symm
    exact ⟨⟨_,this.1⟩,⟨_,this.2⟩⟩
  · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    exact ⟨u,v,(eq_div_iff h).mpr (by push_cast; ring)⟩

variable (γ : SL(2, ℤ))

lemma denom_SL (τ : ℍ) : denom γ τ = (γ 1 0 : ℂ)*τ + γ 1 1 := by
  simpa using ModularGroup.denom_apply γ τ

lemma denom_mul (τ : ℍ) :
    denom γ τ * ((γ • τ : ℍ):ℂ) = (γ 0 0 : ℂ)*τ + γ 0 1 := by
  rw [coe_specialLinearGroup_apply]
  have e : _ := mul_div_cancel₀ ((γ 0 0 : ℂ)*τ + γ 0 1) (denom_ne_zero γ τ)
  simpa [denom_SL] using e

open Matrix in
lemma denom_linv (τ : ℍ) (v : Fin 2 → ℤ) :
    denom γ τ * (v 0 * ((γ • τ : ℍ):ℂ) + v 1) =
      (v ᵥ* γ.val) 0 * (τ:ℂ) + (v ᵥ* γ.val) 1 := by
  rw [mul_add, mul_left_comm _ (v 0 : ℂ), denom_mul, denom_SL]
  simp only [vecMul, dotProduct, Fin.sum_univ_two]
  push_cast
  ring

open Matrix in
lemma denom_latEquiv (τ : ℍ) (v : Fin 2 → ℤ) :
    denom γ τ * (latEquiv (γ • τ) v : ℂ) = (latEquiv τ (v ᵥ* γ.val) : ℂ) := by
  rw [latEquiv_apply, denom_linv, latEquiv_apply]

open Matrix in
lemma std_scale (τ : ℍ) :
    LatticeScale (stdPair (γ • τ)) (stdPair τ) (denom γ τ) where
  ne := denom_ne_zero _ _
  mem z := by
    constructor
    · intro h
      obtain ⟨v,hv⟩ := (latEquiv τ).surjective ⟨_,h⟩
      have e : (latEquiv (γ • τ) (v ᵥ* γ⁻¹.val) : ℂ) = z := by
        apply mul_left_cancel₀ (denom_ne_zero γ τ)
        rw [denom_latEquiv, vecMul_vecMul]
        have hi : γ⁻¹.val * γ.val = 1 :=
          congrArg (fun δ : SL(2, ℤ) => δ.val) (inv_mul_cancel γ)
        rw [hi, vecMul_one, hv]
      exact e ▸ (latEquiv _ _).property
    · intro h
      obtain ⟨v,hv⟩ := (latEquiv (γ • τ)).surjective ⟨_,h⟩
      have e : (latEquiv (γ • τ) v : ℂ) = z := congrArg Subtype.val hv
      rw [← e, denom_latEquiv]
      exact (latEquiv _ _).property

private lemma det_scale {a b c d : ℤ}
    (h : a*(τ:ℂ) + b = t*τ') (j : c*(τ:ℂ) + d = t) :
    ((a*d - b*c : ℤ):ℝ) * τ.im = Complex.normSq t * τ'.im := by
  have e : (a*(τ:ℂ) + b) * starRingEnd ℂ (c*(τ:ℂ) + d) =
      (Complex.normSq t:ℂ) * τ' := by
    rw [h, j, mul_right_comm, Complex.mul_conj]
  have g := congrArg Complex.im e
  simp [-map_add, -map_mul] at g
  push_cast
  linear_combination g

private lemma scale_im_le (s : LatticeScale (stdPair τ') (stdPair τ) t) :
    τ.im ≤ Complex.normSq t * τ'.im := by
  obtain ⟨a,b,h⟩ := mem_lat.mp ((s.mem _).mpr (tau_mem τ'))
  obtain ⟨c,d,j⟩ := mem_lat.mp ((s.mem _).mpr (one_lat τ'))
  rw [mul_one] at j
  have e := det_scale h j
  have hpos : 0 < ((a*d - b*c : ℤ):ℝ) :=
    pos_of_mul_pos_left (e.symm ▸ mul_pos (Complex.normSq_pos.mpr s.ne) τ'.im_pos)
      τ.im_pos.le
  have hp : 0 < a*d - b*c := by exact_mod_cast hpos
  rw [← e]
  exact le_mul_of_one_le_left τ.im_pos.le (by exact_mod_cast (show 1 ≤ a*d - b*c by omega))

lemma LatticeScale.im_eq (s : LatticeScale (stdPair τ') (stdPair τ) t) :
    τ.im = Complex.normSq t * τ'.im := by
  refine le_antisymm (scale_im_le s) ?_
  have h := scale_im_le s.inv
  rwa [map_inv₀, le_inv_mul_iff₀ (Complex.normSq_pos.mpr s.ne)] at h

lemma LatticeScale.modular (s : LatticeScale (stdPair τ') (stdPair τ) t) :
    ∃ γ : SL(2, ℤ), γ • τ = τ' ∧ denom γ τ = t := by
  obtain ⟨a,b,h⟩ := mem_lat.mp ((s.mem _).mpr (tau_mem τ'))
  obtain ⟨c,d,j⟩ := mem_lat.mp ((s.mem _).mpr (one_lat τ'))
  rw [mul_one] at j
  have e := det_scale h j
  have ed : ((a*d - b*c : ℤ):ℝ) = 1 :=
    mul_right_cancel₀ τ.im_ne_zero (by rw [e, one_mul, ← s.im_eq])
  have ed' : a*d - b*c = 1 := by exact_mod_cast ed
  let γ : SL(2, ℤ) := ⟨!![a,b;c,d], by simpa [Matrix.det_fin_two]⟩
  have hd : denom γ τ = t := by rw [denom_SL]; exact j
  refine ⟨γ, UpperHalfPlane.ext (mul_left_cancel₀ (denom_ne_zero γ τ) ?_), hd⟩
  rw [denom_mul, hd]
  exact h

/-! ### Eisenstein series and j -/

open ModularForm EisensteinSeries

lemma std_G (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    (stdPair τ).G k = 2 * riemannZeta k * E hk τ := by
  calc
    _ = ∑' v, eisSummand k v τ := by
      unfold PeriodPair.G
      rw [← (latEquiv τ).tsum_eq]
      refine tsum_congr fun v => ?_
      rw [latEquiv_apply, eisSummand, zpow_neg, zpow_natCast]
    _ = _ := by
      rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
        show E hk τ = 1/2 * eisensteinSeries (N:=1) 0 k τ from rfl]
      ring

lemma tate_sq : ω^2 = -4*(Real.pi:ℂ)^2 := by
  rw [tatePeriod, mul_pow, Complex.I_sq]
  ring

lemma std_g₂ (τ : ℍ) : (stdPair τ).g₂ = ω^4 * E₄ τ / 12 := by
  rw [g₂, std_G τ (by decide), show ω^4 = (ω^2)^2 from by ring, tate_sq]
  norm_num [riemannZeta_four, E₄]; ring

lemma zeta_six : riemannZeta 6 = (Real.pi:ℂ)^6 / 945 := by
  have h := riemannZeta_two_mul_nat (by decide : 3 ≠ 0)
  norm_num [show bernoulli 6 = 1/42 by decide +kernel] at h
  rw [h]; ring

lemma std_g₃ (τ : ℍ) : (stdPair τ).g₃ = -(ω^6) * E₆ τ / 216 := by
  rw [g₃, std_G τ (by decide), show ω^6 = (ω^2)^3 from by ring, tate_sq]
  norm_num [zeta_six, E₆]; ring

lemma std_disc (τ : ℍ) :
    disc (stdPair τ).g₂ (stdPair τ).g₃ = ω^12 * ModularForm.discriminant τ := by
  rw [disc, std_g₂, std_g₃, discriminant_eq_E₄_cube_sub_E₆_sq]; ring

lemma j_pairJ (τ : ℍ) : j τ = pairJ (stdPair τ) := by
  rw [j, pairJ, invariant, std_disc, std_g₂,
    show 1728 * (ω^4 * E₄ τ / 12)^3 = ω^12 * (E₄ τ)^3 by ring,
    mul_div_mul_left _ _ (pow_ne_zero 12 tatePeriod_ne_zero)]

lemma j_eq_iff : j τ = j τ' ↔ ∃ γ : SL(2, ℤ), γ • τ = τ' := by
  rw [j_pairJ, j_pairJ, eq_comm, pairJ_eq]
  constructor
  · rintro ⟨_,s⟩; obtain ⟨g,h,_⟩ := s.modular; exact ⟨g,h⟩
  · rintro ⟨g,rfl⟩; exact ⟨_,std_scale g τ⟩

lemma j_smul (τ : ℍ) : j (γ • τ) = j τ := (j_eq_iff.mpr ⟨γ,rfl⟩).symm

open scoped Manifold

lemma holo_j : MDiff j :=
  (E₄.holo'.pow _).div CuspForm.discriminant.holo' discriminant_ne_zero

lemma limit_q {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F Γ k] (f : F) {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    Tendsto (⇑f) atImInfty (𝓝 ((qExpansion h f).coeff 0)) := by
  simpa [qExpansion_coeff] using
    (((ModularFormClass.analyticAt_cuspFunction_zero f hh hΓ).continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty hh)).congr
        (fun z => SlashInvariantFormClass.eq_cuspFunction f z hΓ hh.ne'))

lemma limit_E₄ : Tendsto (⇑E₄) atImInfty (𝓝 1) := by
  simpa only [E₄, E_qExpansion_coeff_zero _ (by decide : Even 4)] using
    limit_q E₄ one_pos one_mem_strictPeriods_SL

lemma limit_E₆ : Tendsto (⇑E₆) atImInfty (𝓝 1) := by
  simpa only [E₆, E_qExpansion_coeff_zero _ (by decide : Even 6)] using
    limit_q E₆ one_pos one_mem_strictPeriods_SL

local notation "Δ" => ModularForm.discriminant

lemma limit_j_inv (c : ℂ) : Tendsto (fun z => 1 / (j z - c)) atImInfty (𝓝 0) := by
  have d : Tendsto Δ atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  have h : Tendsto (fun z => Δ z / (E₄ z ^ 3 - c * Δ z)) atImInfty (𝓝 0) := by
    simpa using! d.div ((limit_E₄.pow 3).sub (d.const_mul c)) (by simp)
  refine h.congr fun z => ?_
  rw [j, div_sub' (discriminant_ne_zero z), mul_comm c]
  simp

open scoped ModularForm

lemma surj_j : Function.Surjective j := by
  intro c
  by_contra! h
  let f z := 1 / (j z - c)
  have hs (γ : SL(2, ℤ)) : f ∣[(0 : ℤ)] γ = f := by
    funext z
    rw [SL_slash_apply, show f (γ • z) = f z by simp only [f,j_smul]]
    simp
  let F : CuspForm 𝒮ℒ 0 := {
    toFun := f
    holo' := mdifferentiable_const.div (holo_j.sub mdifferentiable_const)
      (fun z => sub_ne_zero.mpr (h z))
    slash_action_eq' := by rintro _ ⟨γ,rfl⟩; exact hs γ
    zero_at_cusps' := by
      intro c' hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
      intro γ _
      change IsZeroAtImInfty (f ∣[(0:ℤ)] γ)
      rw [hs]
      exact limit_j_inv c
  }
  obtain ⟨a,ha⟩ := ModularFormClass.levelOne_weight_zero_const F
  change f = _ at ha
  have : a = 0 := tendsto_nhds_unique (show Tendsto f atImInfty (𝓝 a) by
    rw [ha]; exact tendsto_const_nhds) (limit_j_inv c)
  exact div_ne_zero one_ne_zero (sub_ne_zero.mpr (h UpperHalfPlane.I))
    ((congrFun ha _).trans this)

theorem JTheory.assemblyStep : JTheory := ⟨holo_j, j_eq_iff, surj_j⟩

lemma exists_scale_of_j {L : PeriodPair} (h : j τ = pairJ L) :
    ∃ a, LatticeScale (stdPair τ) L a :=
  pairJ_eq.mp ((j_pairJ _).symm.trans h)

lemma exists_scale_std (L : PeriodPair) : ∃ τ a, LatticeScale (stdPair τ) L a := by
  obtain ⟨τ,h⟩ := surj_j (pairJ L)
  exact ⟨τ,exists_scale_of_j h⟩

lemma uniformizing_pair (p q : ℂ) (h : disc p q ≠ 0) :
    ∃ L : PeriodPair, L.g₂ = p ∧ L.g₃ = q := by
  obtain ⟨τ,hτ⟩ := surj_j (invariant p q)
  rw [j_pairJ] at hτ
  obtain ⟨t,ht,hp,hq⟩ := scale_of_invariant (disc_ne _) h hτ
  have s := scalePair_scale (stdPair τ) t ht
  exact ⟨_,s.g₂.trans hp.symm,s.g₃.trans hq.symm⟩

/-! ### Exponential notation -/

def ex (z : ℂ) : ℂ := Complex.exp (ω*z)

lemma ex_add (z t : ℂ) : ex (z+t) = ex z * ex t := by
  rw [ex, mul_add, Complex.exp_add]; rfl

lemma ex_sub (z t : ℂ) : ex (z-t) = ex z / ex t := by
  rw [ex, mul_sub, Complex.exp_sub]; rfl

@[simp] lemma ex_neg (z : ℂ) : ex (-z) = (ex z)⁻¹ := by simp [ex, Complex.exp_neg]
@[simp] lemma ex_zero : ex 0 = 1 := by simp [ex]
@[simp] lemma ex_one : ex 1 = 1 := by simp [ex]
@[simp] lemma ex_ne (z : ℂ) : ex z ≠ 0 := Complex.exp_ne_zero _

lemma ex_nat (n : ℕ) (z : ℂ) : ex (n*z) = ex z ^ n := by
  simp [ex, mul_left_comm ω, Complex.exp_nat_mul]

lemma ex_int (n : ℤ) (z : ℂ) : ex (n*z) = ex z ^ n := by
  simp [ex, mul_left_comm ω, Complex.exp_int_mul]

@[simp] lemma ex_ic (n : ℤ) : ex n = 1 := by simpa using ex_int n 1
@[simp] lemma ex_nc (n : ℕ) : ex n = 1 := by simpa using ex_nat n 1

lemma ex_eq_one : ex z = 1 ↔ ∃ n : ℤ, z = n := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  rw [mul_comm ω]
  exact mul_left_inj' tatePeriod_ne_zero

lemma ex_half : ex (1/2) = -1 := by
  rw [ex, tatePeriod, show 2*(Real.pi:ℂ)*Complex.I*(1/2)=Real.pi*Complex.I by ring,
    Complex.exp_pi_mul_I]

lemma ex_q (h : ℝ) (z : ℂ) : ex (z/h) = Function.Periodic.qParam h z := by
  rw [ex, tatePeriod, Function.Periodic.qParam, ← mul_div_assoc]

lemma ex_lt (τ : ℍ) : ‖ex τ‖ < 1 := norm_exp_two_pi_I_lt_one τ

lemma ex_lt' (h : 0 < z.im) : ‖ex z‖ < 1 := ex_lt ⟨_,h⟩

lemma ex_deriv (z : ℂ) : HasDerivAt ex (ω * ex z) z := by
  rw [mul_comm]
  simpa [ex] using! ((hasDerivAt_id' z).const_mul ω).cexp

lemma ex_ana (z : ℂ) : AnalyticAt ℂ ex z := by unfold ex; fun_prop

@[fun_prop] lemma ex_ana_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun t => ex (f t)) x := (ex_ana _).comp h

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
