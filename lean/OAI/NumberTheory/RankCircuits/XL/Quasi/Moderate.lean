module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Series

/-!
# Polynomial bounds force regularity at cusps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm
open scoped MatrixGroups Real Manifold Topology


open Filter Function Asymptotics

def Moderate (f : ℍ → ℂ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (z : ℍ) (Y : ℝ), 1 ≤ Y → z.im⁻¹ ≤ Y → ‖f z‖ ≤ C * Y^d

namespace Moderate

variable {f g : ℍ → ℂ}

lemma sub (hf : Moderate f) (hg : Moderate g) : Moderate (f-g) := by
  obtain ⟨d,C,hC,b⟩ := hf
  obtain ⟨e,D,hD,c⟩ := hg
  refine ⟨d+e,C+D,add_nonneg hC hD,fun z Y h k => ?_⟩
  rw [add_mul]
  exact (norm_sub_le ..).trans (add_le_add ((b z Y h k).trans (by gcongr; omega))
    ((c z Y h k).trans (by gcongr; omega)))

lemma smul (hf : Moderate f) (a : ℂ) : Moderate (a • f) := by
  obtain ⟨d,C,hC,b⟩ := hf
  exact ⟨d,‖a‖*C,by positivity,fun z Y h k => by
    rw [Pi.smul_apply,norm_smul,mul_assoc]; gcongr; exact b z Y h k⟩

lemma pre (hf : Moderate f) (t : ℍ → ℍ) (ht : ∀ z, z.im ≤ (t z).im) :
    Moderate (f ∘ t) :=
  let ⟨d,C,hC,b⟩ := hf
  ⟨d,C,hC,fun z Y h k => b _ Y h ((inv_anti₀ z.im_pos (ht z)).trans k)⟩

local notation "qp" => Periodic.qParam

private lemma term (s : PowerSeries ℂ) (d : ℕ) (z : ℍ) (Y : ℝ)
    (h : 1 ≤ Y) (k : z.im⁻¹ ≤ Y) (n : ℕ) (hs : ‖coeff n s‖ ≤ ((n:ℝ)+2)^d) :
    ‖coeff n s * qp 1 z ^ n‖ ≤
      ((d+2).factorial * Real.exp 2 * Y^(d+2)) * (1/((n:ℝ)+2)^2) := by
  rw [norm_mul,norm_pow,Periodic.norm_qParam,div_one,neg_mul,neg_mul,
    ← Real.exp_nat_mul,mul_neg,Real.exp_neg]
  let t := n * (2 * π * z.im)
  have zpos := z.im_pos
  rw [← div_eq_mul_inv,mul_one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  rw [← pow_add]
  have tpos : 0 ≤ t := by unfold t; positivity
  have fac := (div_le_iff₀ (by positivity)).mp
    (Real.pow_div_factorial_le_exp (t+2) (by positivity) (d+2))
  have nle : (n:ℝ)+2 ≤ (t+2)*Y := by
    rw [add_mul]
    have y := (inv_le_iff_one_le_mul₀ zpos).mp k
    unfold t
    rw [mul_assoc,mul_assoc (2*π)]
    exact add_le_add (le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi]) (by nlinarith))) (by linarith)
  refine (pow_le_pow_left₀ (by positivity) nle _).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right fac (pow_nonneg (by linarith) _)).trans_eq ?_
  rw [Real.exp_add]
  change _ = _ * Real.exp t
  ring

lemma expansion (s : PowerSeries ℂ) (d : ℕ)
    (hs : ∀ n, ‖coeff n s‖ ≤ ((n:ℝ)+2)^d) :
    ∃ f, Shows 1 s f ∧ Moderate f := by
  let c (n : ℕ) := 1/((n:ℝ)+2)^2
  have hc : Summable c := by
    simpa [c] using (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr
      (show 1 < 2 by decide))
  let B : ℝ := (d+2).factorial * Real.exp 2
  refine ⟨fun z => ∑' n, coeff n s * qp 1 z ^ n, fun z => ?_,
    d+2, B * ∑' n, c n, mul_nonneg (by unfold B; positivity)
      (tsum_nonneg fun _ => by unfold c; positivity), fun z Y h k => ?_⟩
  · exact ((hc.mul_left _).of_norm_bounded (fun n => term s d z _ (le_max_left ..)
      (le_max_right ..) n (hs n))).hasSum
  · rw [mul_right_comm]
    exact tsum_of_norm_bounded (hc.hasSum.mul_left _) (fun n => term s d z Y h k n (hs n))

private lemma denom_one (γ : SL(2,ℤ)) (z : ℍ) (hz : 1 ≤ z.im) :
    1 ≤ ‖denom γ z‖ := by
  have unit (i : ℤ) (h : i ≠ 0) : (1:ℝ) ≤ |(i:ℝ)| := by
    exact_mod_cast (Int.one_le_abs h)
  by_cases e : γ 1 0 = 0
  · have ne := denom_ne_zero γ z
    simp [ModularGroup.denom_apply, e] at ne ⊢
    exact unit _ ne
  · refine le_trans ?_ (abs_im_le_norm _)
    simpa [ModularGroup.denom_apply, abs_mul, abs_of_pos z.im_pos]
      using one_le_mul_of_one_le_of_one_le (unit _ e) hz

private lemma strip (γ : SL(2,ℤ)) {h : ℝ} (hh : 0 < h) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z : ℍ, 1 ≤ z.im → |z.re| ≤ h →
      (γ • z).im⁻¹ ≤ K * z.im := by
  let c : ℝ := |(γ 1 0:ℝ)|
  let d : ℝ := |(γ 1 1:ℝ)|
  let B := c*(h+1) + d
  refine ⟨max 1 (B^2),le_max_left ..,fun z hz hr => ?_⟩
  have zn : ‖(z:ℂ)‖ ≤ (h+1)*z.im := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    change |z.re| + |z.im| ≤ _
    rw [abs_of_pos z.im_pos]
    nlinarith
  have de : ‖denom γ z‖ ≤ B*z.im := by
    unfold B c d
    rw [add_mul,mul_assoc,ModularGroup.denom_apply]
    refine (norm_add_le ..).trans ?_
    simp
    exact add_le_add (by gcongr) (le_mul_of_one_le_right (by positivity) hz)
  rw [ModularGroup.im_smul_eq_div_normSq, inv_div, normSq_eq_norm_sq,
    div_le_iff₀ z.im_pos, mul_assoc, ← sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) de 2).trans ?_
  rw [mul_pow]
  gcongr
  exact le_max_right ..

lemma periodic_of_shift (f : ℍ → ℂ) (h : ℝ)
    (hs : ∀ z w : ℍ, (z:ℂ) = w + h → f z = f w) :
    Periodic (f ∘ ofComplex) (h:ℂ) := by
  intro w
  rw [comp_apply,comp_apply]
  by_cases hw : 0 < w.im
  · rw [ofComplex_apply_of_im_pos (by simpa using hw),ofComplex_apply_of_im_pos hw]
    exact hs _ _ rfl
  · push Not at hw
    rw [ofComplex_apply_of_im_nonpos (by simpa using hw),ofComplex_apply_of_im_nonpos hw]

lemma exists_strip {h : ℝ} (hh : 0 < h)
    (hp : Periodic (f ∘ ofComplex) (h:ℂ)) (z : ℍ) :
    ∃ w : ℍ, w.im = z.im ∧ |w.re| ≤ h ∧ f w = f z := by
  obtain ⟨m,⟨hm,hm'⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico hh z.re 0
  let w := (z:ℂ) - m • (h:ℂ)
  have e : w.im = z.im := by simp [w]
  have p : 0 < w.im := e.symm ▸ z.im_pos
  refine ⟨⟨w,p⟩,e,?_,?_⟩
  · rw [zero_add] at hm'
    change |w.re| ≤ h
    simpa [w] using (abs_of_nonneg hm).trans_le hm'.le
  have : f (ofComplex w) = f (ofComplex z) := hp.sub_zsmul_eq m
  rwa [ofComplex_apply_of_im_pos p, ofComplex_apply_of_im_pos z.im_pos] at this

lemma periodic_bounded (hd : MDiff f) {h : ℝ} (hh : 0 < h)
    (hp : Periodic (f ∘ ofComplex) (h:ℂ)) (C : ℝ) (d : ℕ)
    (bd : ∀ z : ℍ, 1 ≤ z.im → |z.re| ≤ h → ‖f z‖ ≤ C*z.im^d) :
    IsBoundedAtImInfty f := by
  let Q (z : ℍ) := qp h z
  have hpq : Periodic (Q ∘ ofComplex) (h:ℂ) := by
    refine periodic_of_shift _ _ (fun z w e => ?_)
    unfold Q Periodic.qParam
    rw [e,mul_add,add_div,mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hh.ne'),exp_add,
      exp_two_pi_mul_I,mul_one]
  have diff : MDiff Q := by
    have t : Differentiable ℂ (qp h) := by unfold Periodic.qParam; fun_prop
    exact t.mdifferentiable.comp mdifferentiable_coe
  have qn (z : ℍ) : ‖Q z‖ = Real.exp (-2*π*z.im/h) := Periodic.norm_qParam ..
  have high : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have hz : IsZeroAtImInfty (f*Q) := by
    have lim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d (2*π/h) (by positivity)).comp high).const_mul C
    rw [mul_zero] at lim
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [high.eventually (eventually_ge_atTop 1)] with z hz
    obtain ⟨w,e,r,s⟩ := exists_strip hh hp z
    rw [Pi.mul_apply,norm_mul,← s,comp_apply,Real.rpow_natCast,← mul_assoc,
      show -(2*π/h)*z.im = -2*π*z.im/h by ring, ← qn]
    exact mul_le_mul_of_nonneg_right ((bd w (by rwa [e]) r).trans_eq (by rw [e])) (norm_nonneg _)
  obtain ⟨b,hb⟩ := (hz.exp_decay_atImInfty hh (hp.mul hpq) (hd.mul diff)
    (ZeroAtFilter.boundedAtFilter hz)).isBigOWith
  refine isBigO_iff.mpr ⟨b, ?_⟩
  filter_upwards [hb.bound] with z h
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    ← qn] at h
  simpa using le_of_mul_le_mul_right h (norm_pos_iff.mpr (Periodic.qParam_ne_zero _))

lemma slash_bounded (hf : Moderate f) (hd : MDiff f) (w : ℕ) (γ : SL(2,ℤ))
    {h : ℝ} (hh : 0 < h) (hp : Periodic ((f ∣[(w:ℤ)] γ) ∘ ofComplex) (h:ℂ)) :
    IsBoundedAtImInfty (f ∣[(w:ℤ)] γ) := by
  obtain ⟨d,C,hC,b⟩ := hf
  obtain ⟨K,hK,s⟩ := strip γ hh
  refine periodic_bounded (hd.slash _ _) hh hp (C*K^d) d (fun z hz hr => ?_)
  rw [SL_slash_apply,zpow_neg,zpow_natCast,norm_mul,norm_inv,norm_pow,mul_assoc,← mul_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀
    (denom_one γ z hz)))).trans (b _ _ (one_le_mul_of_one_le_of_one_le hK hz) (s z hz hr))

lemma hol_of_slash (hf : Moderate f) {s : PowerSeries ℂ} (hs : Shows 1 s f)
    {N w : ℕ} (hN : 0 < N) (h : ∀ γ ∈ Γ(N), f ∣[(w:ℤ)] γ = f) :
    s ∈ hol N w := by
  have hd := hs.holomorphic one_pos
  refine ⟨{ toFun := f
            slash_action_eq' := by rintro _ ⟨γ,hγ,rfl⟩; exact h γ hγ
            holo' := hd
            bdd_at_cusps' := ?_ }, hs⟩
  intro c hc
  apply (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range ..))).mpr
  intro γ _
  refine hf.slash_bounded hd w γ (Nat.cast_pos.mpr hN) ?_
  let F : SlashInvariantForm Γ(N) w :=
    ⟨f ∣[(w:ℤ)] γ, by
      rintro _ ⟨x,hx,rfl⟩
      change (f ∣[(w:ℤ)] γ) ∣[(w:ℤ)] x = _
      rw [← SlashAction.slash_mul, ← show (γ*x*γ⁻¹)*γ = γ*x by simp, SlashAction.slash_mul,
        h _ ((Gamma_normal N).conj_mem x hx γ)]⟩
  exact SlashInvariantFormClass.periodic_comp_ofComplex F (by simp)

end Moderate
end OAI.NumberTheory.RankCircuits.XL.Quasi
