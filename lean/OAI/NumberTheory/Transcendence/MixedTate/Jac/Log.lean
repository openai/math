module

public import OAI.NumberTheory.Transcendence.MixedTate.Jac.DiskIntegral
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XAnalyticLog

/-!
# Logarithmic periods are moderate on disks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jac

open AlgebraicGeometry CategoryTheory Analytic Filter Topology

variable {U X D : SchFT qbar} {j : U ⟶ X}

lemma logarithmic_extension {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), z * logDeriv f z = g z := by
  by_cases he : ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0
  · exact ⟨fun _ => 0, analyticAt_const, (he.filter_mono nhdsWithin_le_nhds).mono
      fun z hz => by simp [logDeriv_apply, hz]⟩
  obtain ⟨n,g,hg,hn,eq⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr he
  simp only [sub_zero, smul_eq_mul] at eq
  refine ⟨fun z => n + z * logDeriv g z,
    analyticAt_const.add (analyticAt_id.mul (hg.deriv.div hg hn)), ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eq.eventually_nhds, hg.eventually_analyticAt,
    hg.continuousAt.eventually_ne hn] with z hez hz hz' hne
  change f =ᶠ[𝓝 z] (fun z => z^n * g z) at hez
  change z ≠ 0 at hne
  rw [logDeriv_apply, hez.deriv_eq, hez.eq_of_nhds, ← logDeriv_apply,
    logDeriv_fun_mul (f := fun z => z^n) z (pow_ne_zero _ hne) hz' (by fun_prop) hz.differentiableAt, logDeriv_pow,
    mul_add, mul_div_cancel₀ _ hne]

variable [IsOpenImmersion j.hom]

lemma logarithmic_of_analyticLog {α : Form (U.pt qfiber)}
    (h : α.AnalyticLog (j.an qfiber)) :
    Logarithmic j α := by
  intro φ hd
  have hs := hd.eventually_hol
  obtain ⟨ψ,hψ,e⟩ := hd
  obtain ⟨ι,_,a,b,ha,hb,hl⟩ := h (ψ 0)
  have hbi i := holAt_iff.mp ((hb i).comp hψ)
  choose g hg he using fun i => logarithmic_extension (hbi i)
  refine ⟨fun z => ∑ i, a i (ψ z) * g i z,
    Finset.analyticAt_fun_sum _ fun i _ => (holAt_iff.mp ((ha i).comp hψ)).mul (hg i), ?_⟩
  filter_upwards [hs, eventually_eventually_nhdsWithin.mpr e,
    self_mem_nhdsWithin, hψ.continuousAt.continuousWithinAt.eventually hl,
    eventually_all.mpr he, (eventually_all.mpr fun i =>
      (hbi i).eventually_analyticAt).filter_mono nhdsWithin_le_nhds]
    with z hs' he' hz hl' hg' hb' v
  rw [isOpen_compl_singleton.nhdsWithin_eq hz] at he'
  change (j.an qfiber) ∘ φ =ᶠ[𝓝 z] ψ at he'
  rw [derivativeCoeff, (hl' _ he'.eq_of_nhds).2 φ z rfl hs'.smoothAt,
    map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Ext.eval_ι, (he'.fun_comp (b i)).fderiv_eq,
      ((hb' i).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv,
      ← hg' i, logDeriv_apply]
  change z * (a i (ψ z) / b i (ψ z) * (v * deriv (b i ∘ ψ) z)) = _
  rw [Function.comp_apply]
  ring

lemma logPeriods_le {d : D ⟶ U} {hd : ∀ x, SmoothAt (d.an qfiber) x} :
    logPeriods (j.an qfiber) (d.an qfiber) hd ≤ moderateSpace j d := by
  rintro a ⟨α,_,hc,hw,hl,he⟩
  exact RelativeModerate.of_integral (logarithmic_of_analyticLog hl) hc hw he

end OAI.NumberTheory.Transcendence.MixedTate.Jac
