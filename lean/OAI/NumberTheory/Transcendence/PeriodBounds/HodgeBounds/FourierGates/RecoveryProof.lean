module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.CircleBoundsProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.MeshProof

/-!
# Two-circle recovery

Apply fixed-scale result with the two mesh knobs making b and f small.
For earlier lemmas of this file that are reused, see Sight and
ParallaxProof.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open scoped OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Filter Topology MeasureTheory
open SurfaceEnergy.JetCost CircleBounds

private noncomputable def tolerance (L t : ℝ) :=
  2*t + √((4*L+t)*(t + 8*L*((40*L+t)*t)))

private lemma budget {ι : Type} {w : Board ι} {L μ S T t : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hS : 0 < S) (hT : S ≤ T) (ht : 0 < t)
    (inset : μ*T ≤ t) (long : 1/t/S ≤ w.P * μ) :
    let r := 9*S/10
    let b := μ*(T-r)
    let f := flaw w L (S-r) μ
    2*b + √((4*L+b)*(b+8*L*f)) ≤ tolerance L t := by
  have hp : 0 < (w.P : ℝ) := by exact_mod_cast NeZero.pos w.P
  intro r b f
  have d : S-r = S/10 := by unfold r; ring
  have hu : 0 < S-r := by rw [d]; positivity
  have pb : 0 ≤ b := mul_nonneg hμ.le (by linarith)
  have in₁ : μ*S ≤ t := le_trans (by gcongr) inset
  have bt : b ≤ t := le_trans (mul_le_mul_of_nonneg_left (by unfold r; linarith) hμ.le) inset
  have pf : 0 ≤ f := by unfold f flaw; positivity
  have ft : f ≤ (40*L+t)*t := by
    calc
      f ≤ (40*L+μ*S) / (w.P*μ*S) := by
        refine (min_le_right ..).trans_eq ?_
        rw [d]
        field_simp; ring
      _ ≤ (40*L+t)/(1/t) := by
        gcongr
        exact (div_le_iff₀ hS).mp long
      _ = _ := by field_simp
  unfold tolerance
  gcongr

private lemma rescale {P : ℕ} {ε R : ℝ} (hr : 0 < R)
    (f : Fin P → ℝ) (g : Circle → ℝ)
    (h : √((∑ p, (f p / R)^2) / P) ≤
      √(∫ z, (g z / R)^2 ∂OAI.Analysis.Harmonic.circleMeasure) + ε/√2) :
    √((∑ p, (f p / (R/√2))^2) / P) ≤
      √(∫ z, (g z / (R/√2))^2 ∂OAI.Analysis.Harmonic.circleMeasure) + ε := by
  have v {c : ℝ} (hc : 0 < c) :
      √(∫ z, (g z / c)^2 ∂OAI.Analysis.Harmonic.circleMeasure) = √(∫ z, g z^2 ∂OAI.Analysis.Harmonic.circleMeasure) / c := by
    simp_rw [div_pow]
    rw [integral_div, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hc.le]
  have hr' : 0 < R / √2 := by positivity
  rw [rms_div f hr.le, v hr] at h
  rw [rms_div f hr'.le, v hr']
  field_simp at h ⊢
  exact h

public theorem Recovery.of_prerequisites [Whole.Sidecar] : Recovery where
  sky := Whole.Sidecar.sky
  approximation axes _ _ _ _ _ _ _ h g := g.approx axes h
  estimate L C ε hL hC he := by
    have lim : Tendsto (tolerance L) (𝓝[>] 0) (𝓝 0) := by
      have ct : Continuous (tolerance L) := by unfold tolerance; fun_prop
      simpa [ContinuousWithinAt,tolerance] using ct.continuousWithinAt (x := 0) (s := Set.Ioi 0)
    obtain ⟨t,ht,fee⟩ := (eventually_mem_nhdsWithin.and (lim.eventually
      (ge_mem_nhds (by positivity : 0 < ε/√2)))).exists
    change 0 < t at ht
    refine ⟨1/t,t/(2*C),by positivity,by positivity,fun b hb => ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), separate C⁻¹ hb]
      with k hk h H θ β S R hH hθ hθ' hβ hh hr
    have hs : 0 < S := hh ▸ Real.rpow_pos_of_pos hk β
    have st : S ≤ C*k := hh.symm ▸ ((inv_mul_lt_iff₀ hC).mp (h _ hβ)).le
    refine ⟨hs,st,?_⟩
    intro ι F c _ ax s X G D hd w hw
    obtain ⟨cheap,μ,_,_,lo,hi,len,snap⟩ :=
      CircleBounds.of_prerequisites ax s X w k S (C*k) L R H θ hk hs st hL hr
        ((one_div_pos.mpr ht).trans_le hH) hθ hw
    have charge := budget hL ((div_pos hθ hk).trans_le lo) hs st ht
      (calc
        _ ≤ 2*(t/(2*C))/k * (C*k) := by gcongr; exact hi.trans (by gcongr)
        _ = t := by field_simp)
      ((div_le_div_of_nonneg_right hH hs.le).trans len)
    specialize snap G D hd
    refine ⟨cheap,snap.slices.1,snap.slices.2,fun τ => ⟨snap.outer τ,fun y hy => ?_⟩⟩
    obtain ⟨z,hz⟩ := snap.inner τ
    obtain ⟨_,_,_,_,_,_,bill⟩ := snap.comparison (9*S/10) (by linarith) (by linarith) τ τ y z hy hz
    rw [add_assoc] at bill
    exact rescale hr _ _ (bill.trans (add_le_add le_rfl (charge.trans fee)))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
