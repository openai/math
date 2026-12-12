module

public import Mathlib.Basic.Real.Sign
public import OAI.NumberTheory.Transcendence.Arith.Thesis.LocalHaar
public import OAI.NumberTheory.Transcendence.Arith.Thesis.L
public import OAI.NumberTheory.Transcendence.Arith.CFT.HeckeFinite
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Zeta factors at finite places

Also general twists, analytic behavior under absolute convergence throughout ℂ.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Thesis

lemma analyticAt_power_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (m : X → ℝ) (hm : Measurable m) (hp : ∀ x, 0 < m x)
    (f : X → ℂ) (hi : ∀ s : ℂ, Integrable (fun x => f x * (m x : ℂ)^s) μ)
    (s : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => ∫ x, f x * (m x : ℂ)^s ∂μ) s := by
  let F (t : ℂ) x := f x * (m x : ℂ)^t
  let G (t : ℂ) x := F t x * Complex.log (m x)
  have hd (x) (t) : HasDerivAt (F · x) (G t x) t := by
    have hn : (m x : ℂ) ≠ 0 := by exact_mod_cast (hp x).ne'
    unfold G F
    simp_rw [Complex.cpow_def_of_ne_zero hn, mul_assoc]
    exact (by simpa using (((hasDerivAt_id' t).const_mul (Complex.log (m x))).cexp.const_mul (f x)))
  suffices h : Differentiable ℂ (fun t => ∫ x, F t x ∂μ) from h.analyticAt _
  intro t
  have hb (x u) (hu : u.re ∈ Ioo (t.re-1) (t.re+1)) :
      ‖G u x‖ ≤ ‖F (t-2) x‖ + ‖F (t+2) x‖ := by
    simp only [G,F,norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hp x),
      ← Complex.ofReal_log (hp x).le, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.add_re, Complex.re_ofNat]
    rw [mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rcases le_total 1 (m x) with h|h
    · refine le_add_of_nonneg_of_le (Real.rpow_nonneg (hp x).le _) ?_
      rw [abs_of_nonneg (Real.log_nonneg h)]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (hp x).le)
          (Real.rpow_nonneg (hp x).le _)
        _ ≤ _ := by
          rw [← Real.rpow_add_one (hp x).ne']
          exact Real.rpow_le_rpow_of_exponent_le h (by linarith [hu.2])
    · refine le_add_of_le_of_nonneg ?_ (Real.rpow_nonneg (hp x).le _)
      rw [abs_of_nonpos (Real.log_nonpos (hp x).le h), ← Real.log_inv]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (inv_nonneg.mpr (hp x).le))
          (Real.rpow_nonneg (hp x).le _)
        _ ≤ _ := by
          rw [← div_eq_mul_inv, ← Real.rpow_sub_one (hp x).ne']
          exact Real.rpow_le_rpow_of_exponent_ge (hp x) h (by linarith [hu.1])
  have hs : Complex.re ⁻¹' Ioo (t.re-1) (t.re+1) ∈ 𝓝 t :=
    Complex.continuous_re.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  have hm' : AEStronglyMeasurable (G t) μ :=
    (hi t).1.mul (Measurable.aestronglyMeasurable (by fun_prop))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) hs (Eventually.of_forall fun u => (hi u).1) (hi t)
    hm' (Eventually.of_forall hb)
    ((hi (t-2)).norm.add (hi (t+2)).norm)
    (Eventually.of_forall fun x u _ => hd x u)).2.differentiableAt

end Thesis

namespace CFT.Hecke

open Thesis Place

variable (ψ : Hecke K)

lemma norm_zetaTwist (s : ℂ) (t : Idele K) :
    ‖ψ.zetaTwist s t‖ = Idele.moduleCharacter t ^ s.re := by
  rw [zetaTwist_apply,norm_mul,norm_coe_apply,one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (Idele.moduleCharacter_pos t)]

lemma norm_localTwist (v : Place K) (s : ℂ) (x) :
    ‖ψ.localTwist v s x‖ = v.moduleCharacter x ^ s.re := by
  rw [localTwist_apply,norm_mul,norm_coe_component,one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (v.moduleCharacter_pos x)]

lemma localZeta_integrable {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f)
    {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : v.Completionˣ => f x * ψ.localTwist v s x) v.dmul := by
  have hc := hf.continuous
  exact (hf.integrable_mul_power hs).mono' (by fun_prop) (Eventually.of_forall fun x => by
    rw [norm_mul,norm_localTwist])

lemma localTwist_of_unit (w : FinPlace K) (h : ψ.Unramified w)
    (x : (fin w).Completionˣ) (hx : x ∈ (fin w).subgroup) (s) :
    ψ.localTwist (fin w) s x = 1 := by
  simp [localTwist_apply,h x hx,moduleCharacter_def,(mem_subgroup_fin ..).mp hx]

lemma eventually_localTwist :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subgroup, ∀ s, ψ.localTwist v s x = 1 :=
  eventually_iff_fin.mpr (ψ.eventually_unramified.mono fun w h => ψ.localTwist_of_unit w h)

lemma finite_localTwist (s) (t : Idele K) :
    Function.HasFiniteMulSupport (fun v => ψ.localTwist v s (t v)) :=
  show ∀ᶠ v in cofinite, ψ.localTwist v s (t v) = 1 by
    filter_upwards [ψ.eventually_localTwist,t.eventually_mem] with v hv hx
    exact hv _ hx _

lemma prod_localTwist (s) (t : Idele K) :
    ψ.zetaTwist s t = ∏ᶠ v, ψ.localTwist v s (t v) := by
  have h : HasProd (fun v => ψ.localTwist v s (t v)) (ψ.zetaTwist s t) :=
    (Idele.hasProd_single t).map (ψ.zetaTwist s) (ψ.continuous_zetaTwist s)
  exact h.tprod_eq.symm.trans (tprod_eq_finprod (ψ.finite_localTwist ..))

lemma localZeta_dilate (v : Place K) (f : v.Completion → ℂ) (a : v.Completionˣ) (s) :
    ψ.localZeta v (fun x => f (a.val * x)) s =
      ψ.localTwist v s (a⁻¹) * ψ.localZeta v f s := by
  unfold localZeta
  rw [← integral_mul_left_eq_self _ a⁻¹, ← integral_const_mul]
  congr 1
  funext x
  dsimp only
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ a.ne_zero,
    map_mul,mul_left_comm]

lemma localZeta_mul (v : Place K) (f : v.Completion → ℂ) (c : ℂ) (s) :
    ψ.localZeta v (fun x => c * f x) s = c * ψ.localZeta v f s := by
  simp only [localZeta,mul_assoc,integral_const_mul]

lemma localZeta_sub {v : Place K} {f g : v.Completion → ℂ}
    (hf : v.Test f) (hg : v.Test g) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta v (fun x => f x - g x) s = ψ.localZeta v f s - ψ.localZeta v g s := by
  simp only [localZeta,sub_mul]
  exact integral_sub (ψ.localZeta_integrable hf hs) (ψ.localZeta_integrable hg hs)

variable (w : FinPlace K)

lemma localTwist_uniformizer (h : ψ.Unramified w) (s) :
    ψ.localTwist (fin w) s w.uniformizer = (ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s) := by
  rw [localTwist_apply, h.euler_eq, moduleCharacter_def, deg_fin, w.norm_eq,
    w.ord_uniformizer, zpow_neg, zpow_one, inv_pow, w.step_pow_deg]
  rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
    Complex.arg_ofReal_of_nonneg (by positivity), ite_eq_right Real.pi_ne_zero.symm,
    Complex.ofReal_natCast, Complex.cpow_neg]

private lemma basic_diff (x : (fin w).Completion) :
    (fin w).basic x - (fin w).basic ((w.uniformizer⁻¹).val * x) =
      if ‖x‖ = 1 then 1 else 0 := by
  have e : ‖(w.uniformizer⁻¹).val * x‖ ≤ 1 ↔ ‖x‖ < 1 := by
    rw [← w.norm_lt_step_iff, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
      w.norm_eq, w.ord_uniformizer, zpow_neg_one, inv_inv,
      mul_lt_iff_lt_one_right w.step_pos]
  simp only [basic,indicator,mem_ofPred,e]
  rcases lt_trichotomy ‖x‖ 1 with h|h|h
  · simp [h,h.le,h.ne]
  · simp [h]
  · simp [h.not_ge,h.not_gt,h.ne']

lemma localZeta_unitTest (s) :
    ψ.localZeta (fin w)
      (CFT.Char.unitTest _ ((ψ.component (fin w))⁻¹)) s = 1 := by
  have e (x : (fin w).Completionˣ) :
      CFT.Char.unitTest _ ((ψ.component (fin w))⁻¹) x * ψ.localTwist (fin w) s x =
        ((fin w).subgroup : Set _).indicator (fun _ => (1 : ℂ)) x := by
    rw [Char.unitTest_val,localTwist_apply,moduleCharacter_def]
    have h : ((ψ.component (fin w) x) : ℂ) ≠ 0 := by
      apply norm_ne_zero_iff.mp; simp
    by_cases hx : ‖x.val‖ = 1 <;> simp [indicator,hx,h]
  simp_rw [localZeta,e]
  rw [integral_indicator (fin w).isOpen_subgroup.measurableSet, setIntegral_const,
    measureReal_def, dmul_units]
  simp

lemma localZeta_basic (h : ψ.Unramified w) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (fin w) (fin w).basic s = (ψ.eulerDen w s)⁻¹ := by
  have hv := test_basic w
  have e := ψ.localZeta_sub hv (hv.dilate w.uniformizer⁻¹) hs
  rw [localZeta_dilate, inv_inv, localTwist_uniformizer _ _ h] at e
  apply eq_inv_of_mul_eq_one_left
  rw [eulerDen, mul_comm, sub_mul, one_mul, ← e, ← ψ.localZeta_unitTest w s]
  unfold localZeta
  congr 1
  funext x
  dsimp only
  rw [basic_diff,Char.unitTest_val]
  split
  · next hx => simp [h x ((mem_subgroup_fin ..).mpr hx)]
  rfl

lemma localZeta_basic_ram (h : ¬ ψ.Unramified w) (s : ℂ) :
    ψ.localZeta (fin w) (fin w).basic s = 0 := by
  unfold Unramified at h
  push Not at h
  obtain ⟨a,ha,hn⟩ := h
  have e := ψ.localZeta_dilate (fin w) (fin w).basic a⁻¹ s
  have hx := (mem_subgroup_fin ..).mp ha
  rw [funext (basic_dilate (a⁻¹).val (by simp [hx])),
    inv_inv,localTwist_apply,moduleCharacter_def,hx,one_pow,
    Complex.ofReal_one,Complex.one_cpow,mul_one] at e
  by_contra h
  exact hn (Subtype.ext ((mul_eq_right₀ h).mp e.symm))

private lemma one_lt_q : 1 < (w.asIdeal.absNorm : ℝ) := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm w

lemma integral_norm_basic {s : ℂ} (hs : 0 < s.re) :
    (∫ x : (fin w).Completionˣ, ‖(fin w).basic x * ψ.localTwist (fin w) s x‖ ∂(fin w).dmul)
      = (1 - (w.asIdeal.absNorm : ℝ)^(-s.re))⁻¹ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_cpow (by positivity),Complex.ofReal_natCast,Complex.ofReal_neg,
    ← integral_complex_ofReal]
  have e := localZeta_basic (1 : Hecke K) w unramified_one (s := s.re) (by simpa)
  rw [eulerDen,euler_one] at e
  change _ = (1 - 1 * _)⁻¹ at e
  rw [one_mul] at e
  rw [←e,localZeta]
  congr 1
  funext x
  rw [norm_mul,norm_localTwist,Complex.ofReal_mul,
    Complex.ofReal_cpow ((fin w).moduleCharacter_pos x).le, localTwist_apply]
  by_cases h : ‖x.val‖ ≤ 1 <;> simp [basic,h]

lemma norm_euler_term (h : ψ.Unramified w) (s : ℂ) :
    ‖(ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s)‖ =
      (w.asIdeal.absNorm : ℝ) ^ (-s.re) := by
  rw [norm_mul,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (one_lt_q w)),
    Complex.neg_re,h.euler_eq,norm_coe_component,one_mul]

lemma norm_euler_term_le (s : ℂ) :
    ‖(ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s)‖ ≤
      (w.asIdeal.absNorm : ℝ) ^ (-s.re) := by
  by_cases h : ψ.Unramified w
  · exact (ψ.norm_euler_term w h s).le
  simp [euler,h, Real.rpow_nonneg]

lemma den_ne {s : ℂ} (hs : s.re ≠ 0) : ψ.eulerDen w s ≠ 0 := by
  by_cases h : ψ.Unramified w
  · intro he
    have eq := ψ.norm_euler_term w h s
    rw [←sub_eq_zero.mp he,norm_one] at eq
    have e : -s.re = 0 := (Real.strictMono_rpow_of_base_gt_one (one_lt_q w)).injective
      (eq.symm.trans (Real.rpow_zero _).symm)
    exact hs (by simpa using e)
  simp [eulerDen,euler,h]

variable {w} {f : (fin w).Completion → ℂ}

lemma localZeta_entire_of_vanish (hf : (fin w).Test f) (h0 : f 0 = 0) (s) :
    AnalyticAt ℂ (ψ.localZeta (fin w) f) s := by
  have hc : HasCompactSupport (fun x : (fin w).Completionˣ => f x) := by
    have h : 0 ∉ tsupport f := notMem_tsupport_iff_eventuallyEq.mpr (by
      filter_upwards [hf.1.eventually_eq 0] with x hx
      exact hx.trans h0)
    exact .of_support_subset_isCompact ((fin w).isCompact_units_preimage hf.2 h)
      (fun _ hx => subset_tsupport _ hx)
  unfold localZeta
  simp_rw [localTwist_apply, ← mul_assoc]
  apply analyticAt_power_integral (fun x : (fin w).Completionˣ => (fin w).moduleCharacter x)
    (by fun_prop) ((fin w).moduleCharacter_pos) (fun x => f x * (ψ.component (fin w) x : ℂ))
  intro t
  simp_rw [mul_assoc, ← localTwist_apply]
  have hfc := hf.continuous
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.mul_right

lemma exists_localZeta_num (hf : (fin w).Test f) :
    ∃ F : ℂ → ℂ, (∀ s, AnalyticAt ℂ F s) ∧
      ∀ s : ℂ, 0 < s.re → ψ.localZeta (fin w) f s = F s * (ψ.eulerDen w s)⁻¹ := by
  let g (x) := f x - f 0 * (fin w).basic x
  have hg : (fin w).Test g := by
    unfold g
    simp_rw [sub_eq_add_neg, ← neg_mul]
    exact hf.add ((test_basic w).const_mul _)
  have h0 : g 0 = 0 := by simp [g,basic]
  refine ⟨fun s => ψ.localZeta (fin w) g s * ψ.eulerDen w s +
      (if ψ.Unramified w then f 0 else 0), fun s => ?_, fun s hs => ?_⟩
  · exact ((ψ.localZeta_entire_of_vanish hg h0 s).mul
      (ψ.analyticAt_eulerDen w s)).add analyticAt_const
  have e := ψ.localZeta_sub hf ((test_basic w).const_mul (f 0)) hs
  rw [localZeta_mul] at e
  rw [add_mul,mul_assoc,mul_inv_cancel₀ (ψ.den_ne w hs.ne'),mul_one,e]
  split
  · next h => rw [localZeta_basic _ _ h hs, sub_add_cancel]
  · next h => simp [localZeta_basic_ram _ _ h]

end CFT.Hecke

namespace CFT.Hecke
open Place Place.Infinity

variable (ψ : Hecke K) {w : InfinitePlace K}

lemma component_real_pow (hw : w.IsReal) (k : ℕ) (hk : ψ.parity w = (-1)^k)
    (x : (inf w).Completionˣ) :
    (ψ.component (inf w) x : ℂ) = (Real.sign (equivReal hw x) : ℂ)^k := by
  have hx : equivReal hw x ≠ 0 := (map_ne_zero_iff _ (equivReal hw).injective).mpr x.ne_zero
  simp only [component_inf, sign_real hw]
  split
  · next h => rw [Real.sign_of_pos h]; simp
  · next h =>
    rw [Real.sign_of_neg (lt_of_le_of_ne (not_lt.mp h) hx),hk]
    simp

lemma localZeta_real (hw : w.IsReal) (k : ℕ) (hk : ψ.parity w = (-1)^k)
    (f : ℝ → ℂ) (s : ℂ) :
    ψ.localZeta (inf w) (fun x => f (equivReal hw x)) s =
      ∫ x : ℝ, f x * (Real.sign x : ℂ)^k * (↑|x| : ℂ)^(s-1) := by
  apply (dmul_real hw _ _ _).2
  intro x
  rw [localTwist_apply, component_real_pow _ hw k hk, moduleReal hw]
  have hp := (inf w).moduleCharacter_pos x
  rw [moduleReal hw] at hp
  rw [Complex.cpow_sub _ _ (by exact_mod_cast hp.ne'), Complex.cpow_one,
    ← mul_assoc, mul_div_assoc]

lemma localZeta_complex (hw : w.IsComplex) (f : ℂ → ℂ) (s : ℂ) :
    ψ.localZeta (inf w) (fun x => f (equivComplex hw x)) s =
      2 * ∫ x : ℂ, f x * (‖x‖ : ℂ)^(2*(s-1)) := by
  apply (dmul_complex hw _ _ _).2
  intro x
  have hp := (inf w).moduleCharacter_pos x
  rw [moduleComplex hw] at hp
  have e (r : ℝ) (hr : 0 ≤ r) :
      (r : ℂ)^(2*(s-1)) = ((r^2 : ℝ) : ℂ)^(s-1) := by
    simpa using Complex.cpow_mul_ofReal_nonneg hr 2 (s-1)
  rw [localTwist_apply, component_inf, ite_eq_left (sign_complex hw _), moduleComplex hw,
    e _ (norm_nonneg _), Complex.cpow_sub _ _ (by exact_mod_cast hp.ne'), Complex.cpow_one]
  have h1 : ((1:qbar) : ℂ) = 1 := rfl
  rw [h1,one_mul,mul_div_assoc]

end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith
