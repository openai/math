module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import OAI.NumberTheory.Transcendence.Exponential.ME.Columns
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-! # Eisenstein series and Ramanujan's differential equations

Connect our ME disk functions to Mathlib modular forms. Prove Ramanujan's equations
by observing that the differences would be level-one cusp forms of small weight.
Also some preliminaries on analytic functions on the upper half-plane expressed via q.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

local notation "ω" => 2 * π * I

/-- The period-one Fourier parameter. -/
def qmap : ℂ → ℂ := Function.Periodic.qParam 1

lemma qmap_apply (z : ℂ) : qmap z = exp (ω * z) := by
  simp [qmap, Function.Periodic.qParam]

lemma norm_qmap_lt (z : ℍ) : ‖qmap z‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one one_pos z.im_pos

lemma exists_qmap {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) : ∃ z : ℍ, qmap z = q :=
  ⟨⟨_, Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩,
    Function.Periodic.qParam_right_inv one_ne_zero hq0⟩

lemma hasDerivAt_qmap (z : ℂ) : HasDerivAt qmap (ω * qmap z) z := by
  rw [funext qmap_apply]
  simpa [mul_comm (ω)] using ((hasDerivAt_id' z).const_mul (ω)).cexp


lemma tendsto_qmap : Tendsto (fun z : ℍ => qmap z) atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty one_pos

/-- A function expressed via an analytic disk function. -/
structure InQ (f : ℍ → ℂ) (g : ℂ → ℂ) : Prop where
  an {q : ℂ} : ‖q‖ < 1 → AnalyticAt ℂ g q
  eq (z : ℍ) : f z = g (qmap z)

namespace InQ

variable {f : ℍ → ℂ} {g : ℂ → ℂ}

lemma tendsto (h : InQ f g) : Tendsto f atImInfty (𝓝 (g 0)) := by
  rw [funext h.eq]
  exact (h.an (by simp)).continuousAt.tendsto.comp tendsto_qmap

lemma diff (h : InQ f g) : InQ (D f) (fun q => q * deriv g q) := by
  refine ⟨fun hq => analyticAt_id.mul (h.an hq).deriv, fun z => ?_⟩
  have he : f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] g ∘ qmap := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, h.eq, ofComplex_apply_of_im_pos hw]
    rfl
  rw [normalizedDerivOfComplex, he.deriv_eq,
    ((h.an (norm_qmap_lt z)).differentiableAt.hasDerivAt.comp _ (hasDerivAt_qmap z)).deriv]
  rw [← div_eq_inv_mul, div_eq_iff two_pi_I_ne_zero]
  ring

lemma tendsto_diff (h : InQ f g) : Tendsto (D f) atImInfty (𝓝 0) := by
  simpa only [zero_mul] using h.diff.tendsto

end InQ

lemma inQ_ofHasSum {f : ℍ → ℂ} {a : ℕ → ℂ}
    (h : ∀ z : ℍ, HasSum (fun n => a n * qmap z ^ n) (f z)) :
    InQ f (fun q => ∑' n, a n * q ^ n) := by
  refine ⟨?_, fun z => (h z).tsum_eq.symm⟩
  intro q hq
  simp only [← smul_eq_mul, ← FormalMultilinearSeries.ofScalars_sum_eq]
  apply FormalMultilinearSeries.analyticOnNhd
  obtain ⟨r,hqr,hr⟩ := exists_between hq
  have hr0 : 0 < r := (norm_nonneg q).trans_lt hqr
  obtain ⟨z,hz⟩ := exists_qmap (q := (r : ℂ)) (by simpa [abs_of_pos hr0]) (by exact_mod_cast hr0.ne')
  have hed : edist q 0 < (r.toNNReal : ENNReal) := by
    change edist q 0 < ENNReal.ofReal r
    rwa [edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff hr0]
  refine lt_of_lt_of_le hed (FormalMultilinearSeries.le_radius_of_summable _ ?_)
  simpa [hz, norm_mul, abs_of_pos hr0, hr0.le, FormalMultilinearSeries.ofScalars_norm]
    using (h z).summable.norm

lemma sum_E2 (z : ℍ) :
    HasSum (fun n => (eisCoeff 1 (-24) n : ℂ) * qmap z ^ n) (E2 z) := by
  simpa [qmap_apply, eisCoeff] using hasSum_qExpansion_E2 z

lemma sum_modular {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    HasSum (fun n => (qExpansion 1 f).coeff n * qmap z ^ n) (f z) :=
  UpperHalfPlane.hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) z

lemma qexp_E4 (n : ℕ) :
    (qExpansion 1 E₄).coeff n = (eisCoeff 3 240 n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨2,rfl⟩]
  norm_num [eisCoeff, show bernoulli 4 = -1 / 30 by decide +kernel]

lemma qexp_E6 (n : ℕ) :
    (qExpansion 1 E₆).coeff n = (eisCoeff 5 (-504) n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨3,rfl⟩]
  norm_num [eisCoeff, show bernoulli 6 = 1 / 42 by decide +kernel]

lemma sum_E4 (z : ℍ) :
    HasSum (fun n => (eisCoeff 3 240 n : ℂ) * qmap z ^ n) (E₄ z) := by
  simpa only [qexp_E4] using sum_modular E₄ z

lemma sum_E6 (z : ℍ) :
    HasSum (fun n => (eisCoeff 5 (-504) n : ℂ) * qmap z ^ n) (E₆ z) := by
  simpa only [qexp_E6] using sum_modular E₆ z

lemma eis_zero (p : ℕ) (c : ℤ) : eis p c 0 = 1 := by
  rw [eis, tsum_eq_single 0 (by intros; rw [zero_pow (by assumption), mul_zero])]
  simp [eisCoeff]

lemma inQ_E2 : InQ E2 eq2 := inQ_ofHasSum sum_E2
lemma tendsto_E2 : Tendsto E2 atImInfty (𝓝 1) := by
  simpa only [eq2, eis_zero] using inQ_E2.tendsto

lemma inQ_E4 : InQ E₄ eq4 := inQ_ofHasSum sum_E4
lemma tendsto_E4 : Tendsto E₄ atImInfty (𝓝 1) := by
  simpa only [eq4, eis_zero] using inQ_E4.tendsto

lemma inQ_E6 : InQ E₆ eq6 := inQ_ofHasSum sum_E6
lemma tendsto_E6 : Tendsto E₆ atImInfty (𝓝 1) := by
  simpa only [eq6, eis_zero] using inQ_E6.tendsto

lemma modular_slash {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2,ℤ)) :
    ⇑f ∣[k] γ = ⇑f :=
  SlashInvariantForm.slash_action_eqn f _ ⟨γ,rfl⟩

lemma sub_slash (k : ℤ) (γ : SL(2,ℤ)) (f g : ℍ → ℂ) :
    (f - g) ∣[k] γ = f ∣[k] γ - g ∣[k] γ := by
  ext z
  simp [SL_slash_apply, sub_mul]

private lemma low {k : ℤ} (hk : k < 12) {f : ℍ → ℂ} {a : ℂ}
    (g : ModularForm 𝒮ℒ k) (hg : Tendsto g atImInfty (𝓝 1))
    (hf : MDiff f) (hs : ∀ γ : SL(2,ℤ), f ∣[k] γ = f)
    (ha : Tendsto f atImInfty (𝓝 a)) (z : ℍ) : f z = a * g z := by
  have s (γ : SL(2,ℤ)) : (f - a • ⇑g) ∣[k] γ = f - a • ⇑g := by
    rw [sub_slash, hs, SL_smul_slash, modular_slash]
  let F : CuspForm 𝒮ℒ k :=
    { toFun := f - a • ⇑g
      slash_action_eq' := fun _ ⟨γ,hγ⟩ => hγ ▸ s γ
      holo' := hf.sub ((ModularFormClass.holo g).const_smul _)
      zero_at_cusps' := by
        intro _ hc
        apply (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr
        intro γ _
        rw [s]
        change Tendsto _ atImInfty (𝓝 (0 : ℂ))
        simpa using! ha.sub (hg.const_mul a) }
  apply sub_eq_zero.mp
  change F z = 0
  rw [rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) F]
  rfl

private lemma low_serre {k : ℤ} (hk : k + 2 < 12)
    (f : ModularForm 𝒮ℒ k) (hf : Tendsto f atImInfty (𝓝 1))
    (hf' : Tendsto (D f) atImInfty (𝓝 0))
    (g : ModularForm 𝒮ℒ (k + 2)) (hg : Tendsto g atImInfty (𝓝 1))
    (z : ℍ) :
    serreDerivative k f z = (-(k : ℂ) * 12⁻¹) * g z := by
  have hd := ModularFormClass.holo f
  refine low hk g hg (serreDerivative_mdifferentiable _ hd)
    (fun γ => serreDerivative_slash_invariant hd (modular_slash f γ)) ?_ z
  rw [serreDerivative_eq]
  simpa using hf'.sub ((tendsto_E2.const_mul ((k : ℂ) * 12⁻¹)).mul hf)

theorem diff_E4 (z : ℍ) : D E₄ z = (E2 z * E₄ z - E₆ z) / 3 := by
  have h := low_serre (k := 4) (by decide) E₄ tendsto_E4 inQ_E4.tendsto_diff E₆ tendsto_E6 z
  rw [serreDerivative_apply] at h
  push_cast at h
  linear_combination h

theorem diff_E6 (z : ℍ) : D E₆ z = (E2 z * E₆ z - E₄ z ^ 2) / 2 := by
  have hg : Tendsto (fun z => E₄ z * E₄ z) atImInfty (𝓝 1) := by simpa using tendsto_E4.mul tendsto_E4
  have h := low_serre (k := 6) (by decide) E₆ tendsto_E6 inQ_E6.tendsto_diff (E₄.mul E₄) hg z
  change _ = _ * (E₄ z * E₄ z) at h
  rw [serreDerivative_apply] at h
  push_cast at h
  linear_combination h

lemma denom_SL (γ : SL(2,ℤ)) (z : ℂ) :
    denom γ z = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := by
  simp [denom]

lemma E2_slash (γ : SL(2,ℤ)) (z : ℍ) :
    (E2 ∣[(2 : ℤ)] γ) z = E2 z + 12 * (ω)⁻¹ * ((γ 1 0 : ℂ) / denom γ z) := by
  rw [E2_slash_action, riemannZeta_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [denom_ne_zero, hπ, I_ne_zero]
  ring_nf
  rw [I_sq]
  ring

private lemma diff_E2_slash (γ : SL(2,ℤ)) (z : ℍ) :
    D (E2 ∣[(2 : ℤ)] γ) z = D E2 z - 12 * ((ω)⁻¹ * ((γ 1 0 : ℂ) / denom γ z)) ^ 2 := by
  have he : (E2 ∣[(2 : ℤ)] γ) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)]
      fun w => (E2 ∘ ofComplex) w + 12 * (ω)⁻¹ * ((γ 1 0 : ℂ) / denom γ w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, E2_slash, Function.comp_apply, ofComplex_apply_of_im_pos hw]
  have hd : HasDerivAt (denom γ) (γ 1 0 : ℂ) z := by
    rw [funext (denom_SL γ)]
    simpa using ((hasDerivAt_id' (z : ℂ)).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
  have he2 := (mdifferentiableAt_iff.mp (E2_mdifferentiable z)).hasDerivAt
  rw [normalizedDerivOfComplex, normalizedDerivOfComplex, he.deriv_eq,
    (he2.fun_add (((hasDerivAt_const _ (γ 1 0 : ℂ)).fun_div hd (denom_ne_zero γ z)).const_mul _)).deriv]
  ring

theorem diff_E2 (z : ℍ) : D E2 z = (E2 z ^ 2 - E₄ z) / 12 := by
  have hd := E2_mdifferentiable
  let f := D E2 - ((12 : ℂ)⁻¹) • (E2 * E2)
  have hfd : MDiff f :=
    (normalizedDerivOfComplex_mdifferentiable hd).sub ((hd.mul hd).const_smul _)
  have hs (γ : SL(2,ℤ)) : f ∣[(4 : ℤ)] γ = f := by
    funext w
    have h := diff_E2_slash γ w
    rw [normalizedDerivOfComplex_SL_slash hd, Pi.sub_apply, E2_slash] at h
    push_cast at h
    change (f ∣[(2 + 2 : ℤ)] γ) w = f w
    dsimp only [f]
    rw [sub_slash, SL_smul_slash, mul_slash_SL2]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, E2_slash]
    rw [show (2 + 2 : ℤ) = 4 by decide]
    linear_combination h
  have ht : Tendsto f atImInfty (𝓝 (-(12 : ℂ)⁻¹)) := by
    simpa using! inQ_E2.tendsto_diff.sub ((tendsto_E2.mul tendsto_E2).const_mul (12 : ℂ)⁻¹)
  have h := low (by decide) E₄ tendsto_E4 hfd hs ht z
  change D E2 z - 12⁻¹ * (E2 z * E2 z) = _ at h
  linear_combination h

lemma hasDerivAt_normalized {f : ℍ → ℂ} (hf : MDiff f) (z : ℍ) :
    HasDerivAt (f ∘ ofComplex) (ω * D f z) z := by
  rw [normalizedDerivOfComplex, mul_inv_cancel_left₀ two_pi_I_ne_zero]
  exact (mdifferentiableAt_iff.mp (hf z)).hasDerivAt

theorem hasDerivAt_E2 (z : ℍ) :
    HasDerivAt (E2 ∘ ofComplex) (ω * ((E2 z ^ 2 - E₄ z) / 12)) z := by
  rw [← diff_E2]
  exact hasDerivAt_normalized E2_mdifferentiable _

theorem hasDerivAt_E4 (z : ℍ) :
    HasDerivAt (E₄ ∘ ofComplex) (ω * ((E2 z * E₄ z - E₆ z) / 3)) z := by
  rw [← diff_E4]
  exact hasDerivAt_normalized (ModularFormClass.holo _) _

theorem hasDerivAt_E6 (z : ℍ) :
    HasDerivAt (E₆ ∘ ofComplex) (ω * ((E2 z * E₆ z - E₄ z ^ 2) / 2)) z := by
  rw [← diff_E6]
  exact hasDerivAt_normalized (ModularFormClass.holo _) _

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
