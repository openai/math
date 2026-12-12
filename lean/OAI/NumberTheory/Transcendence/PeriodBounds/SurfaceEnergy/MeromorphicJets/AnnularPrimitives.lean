module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Annulus
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Primitives on annuli

Uses and adapts MumfordTate.Laurent.Complex, notably Euler primitive
and summability bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open Set Filter Metric
open scoped Topology

variable {r R : ℝ} {f g h : ℂ → ℂ} {z : ℂ}

private lemma div_int (x : ℂ) (n : ℤ) : ‖x / n‖ ≤ ‖x‖ := by
  by_cases hn : n = 0
  · simp [hn]
  rw [norm_div,Complex.norm_intCast]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast Int.one_le_abs hn)

lemma prim (hr : 0 ≤ r) (hR : r < R) (hf : AnalyticOnNhd ℂ f (hoop r R)) :
    ∃ (c : ℂ) (g : ℂ → ℂ), ∀ z ∈ hoop r R, HasDerivAt g (f z - c/z) z := by
  obtain ⟨a,ha⟩ := hoop_sum hr hR hf
  let p (i : ℤ) (z : ℂ) := a i / (i+1:ℂ) * z^(i+1)
  let d (i : ℤ) (z : ℂ) := if i = -1 then 0 else a i * z^i
  refine ⟨a (-1),fun z => ∑' i, p i z, fun z hz => ?_⟩
  obtain ⟨hs,M,hM,hm⟩ := ha z hz
  have hn := hoop_ne hr hz
  have hd : HasSum (fun i => d i z) (f z - a (-1)/z) := by
    convert! hs.sub (hasSum_ite_eq (-1) (a (-1)/z)) using 1
    funext i
    by_cases hi : i = -1 <;> simp [hi,d,div_eq_mul_inv]
  rw [← hd.tsum_eq]
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hm.and (eventually_ne_nhds hn))
  refine hasDerivAt_tsum_of_isPreconnected hM isOpen_ball (convex_ball z ε).isPreconnected
    ?_ ?_ (mem_ball_self hε) ?_ (mem_ball_self hε)
  · intro i w hw
    convert! (hasDerivAt_zpow (i+1) w (Or.inl (he hw).2)).const_mul (a i / (i+1:ℂ)) using 1
    by_cases hi : i = -1
    · simp [hi,d]
    simp [hi,d]
    have : (i:ℂ)+1 ≠ 0 := by exact_mod_cast show i+1 ≠ 0 by omega
    field_simp
  · intro i w hw
    apply le_trans _ ((he hw).1 i)
    unfold d; split
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  · refine (hs.summable.mul_right z).norm.of_norm_bounded fun i => ?_
    unfold p
    rw [div_mul_eq_mul_div, zpow_add₀ hn,zpow_one, ← mul_assoc]
    simpa only [Int.cast_add, Int.cast_one] using div_int _ (i+1)

open LaurentSeries HahnSeries

lemma repPrim {s : ℂ⸨X⸩} (hs : Represents s R f) :
    Represents s.eulerPrim R s.eulerPrim.sumAt := by
  intro z hn hz
  apply Summable.hasSum
  refine (HasSum.summable (hs hn hz)).norm.of_norm_bounded fun i => ?_
  rw [coeff_eulerPrim, div_mul_eq_mul_div]
  exact div_int _ _

lemma polePrim (hR : 0 < R) (hm : MeromorphicAt f 0)
    (hf : AnalyticOnNhd ℂ f (hoop 0 R)) :
    ∃ (c : ℂ) (g : ℂ → ℂ), MeromorphicAt g 0 ∧
      ∀ z ∈ hoop 0 R, HasDerivAt g (f z - c/z) z := by
  rw [hoop_lp] at *
  obtain ⟨s,hs⟩ := LaurentSeries.exists_represents (analyticAt_id.meromorphicAt.mul hm)
    (differentiableOn_id.mul hf.differentiableOn)
  have hp := repPrim hs
  refine ⟨s.coeff 0,_, (hp.atZero hR).meromorphicAt, fun z hz => ?_⟩
  have h := (Represents.single (1:ℤ) 1).mul hp.derivative
  rw [eulerPrim_eqn] at h
  have he := (h hz.1 hz.2).unique ((hs.sub (Represents.single ..)) hz.1 hz.2)
  simp at he
  convert! (hp.analyticOnNhd z hz).differentiableAt.hasDerivAt using 1
  have hn := hz.1
  field_simp
  linear_combination -he

open Complex

lemma stripeConn : IsPreconnected (exp ⁻¹' hoop r R) := by
  let s := Real.exp ⁻¹' Ioo r R
  have e : exp ⁻¹' hoop r R = reCLM ⁻¹' s := by
    ext; simp [hoop,norm_exp,s]
  rw [e]
  have hs : s.OrdConnected := ⟨fun a ha b hb _ hx =>
      ⟨ha.1.trans_le (Real.exp_le_exp.mpr hx.1),
       (Real.exp_le_exp.mpr hx.2).trans_lt hb.2⟩⟩
  exact ((hs.convex).linear_preimage reCLM.toLinearMap).isPreconnected

local notation "period" => (2 * (Real.pi : ℂ) * I)

lemma stripeConst (hr : 0 ≤ r) (hR : r < R)
    (hf : ∀ z, exp z ∈ hoop r R → HasDerivAt f 0 z) :
    ∃ z, exp z ∈ hoop r R ∧ f (z + period) = f z ∧
      ∀ w, exp w ∈ hoop r R → f w = f z := by
  obtain ⟨x,hx⟩ := hoop_nonempty hr hR
  let z := log x
  have hz : exp z ∈ hoop r R := by rwa [exp_log (hoop_ne hr hx)]
  have c w (hw : exp w ∈ hoop r R) : f w = f z :=
    (open_hoop.preimage continuous_exp).is_const_of_deriv_eq_zero stripeConn
      (fun _ h => (hf _ h).differentiableAt.differentiableWithinAt)
      (fun _ h => (hf _ h).deriv) hw hz
  exact ⟨z,hz,c _ (by simpa [exp_add]),c⟩

lemma stripePole (hr : 0 ≤ r) (hR : r < R) {c : ℂ}
    (hf : ∀ z ∈ hoop r R, HasDerivAt f (c/z) z) :
    c = 0 ∧ ∃ a, ∀ z ∈ hoop r R, f z = a := by
  have h (z) (hz : exp z ∈ hoop r R) : HasDerivAt (fun w => f (exp w) - c*w) 0 z := by
    convert! ((hf _ hz).comp z (hasDerivAt_exp z)).sub ((hasDerivAt_id' z).const_mul c) using 1
    rw [div_mul_cancel₀ _ (exp_ne_zero _),mul_one,sub_self]
  obtain ⟨z,-,hp,hc⟩ := stripeConst hr hR h
  simp [exp_add,mul_add, Real.pi_ne_zero] at hp
  subst c
  refine ⟨rfl,f (exp z),fun w hw => ?_⟩
  have e := exp_log (hoop_ne hr hw)
  simpa [e] using hc (log w) (e.symm ▸ hw)

/-- Continue a primitive inwards. -/
lemma extendPrim (hr : 0 ≤ r) (hR : r < R)
    (hm : MeromorphicAt f 0) (hf : AnalyticOnNhd ℂ f (hoop 0 R))
    (hg : ∀ z ∈ hoop r R, HasDerivAt g (f z) z) :
    ∃ h, MeromorphicAt h 0 ∧ (∀ z ∈ hoop 0 R, HasDerivAt h (f z) z) ∧ EqOn h g (hoop r R) := by
  obtain ⟨c,h,h0,hh⟩ := polePrim (hr.trans_lt hR) hm hf
  have hd z (hz : z ∈ hoop r R) : HasDerivAt (g-h) (c/z) z := by
    simpa using (hg z hz).sub (hh z ⟨hr.trans_lt hz.1,hz.2⟩)
  obtain ⟨rfl,a,ha⟩ := stripePole hr hR hd
  simp only [zero_div,sub_zero] at hh
  exact ⟨fun z => a + h z, analyticAt_const.meromorphicAt.add h0,
    fun _ hz => (hh _ hz).const_add a, fun z hz => (sub_eq_iff_eq_add.mp (ha z hz)).symm⟩

lemma hoopFactor (hr : 0 ≤ r) (hR : r < R) (hf : AnalyticOnNhd ℂ f (hoop r R))
    (hn : ∀ z ∈ hoop r R, f z ≠ 0) :
    ∃ i : ℤ, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (hoop r R) ∧
      ∀ z ∈ hoop r R, f z = z ^ i * exp (g z) := by
  obtain ⟨c,g,hg⟩ := prim hr hR (hf.deriv.div hf hn)
  let u w := g (exp w) + c*w
  let p w := f (exp w) / exp (u w)
  have hp w (hw : exp w ∈ hoop r R) : HasDerivAt p 0 w := by
    convert! ((hf _ hw).differentiableAt.hasDerivAt.comp w (hasDerivAt_exp w)).div
      ((((hg _ hw).comp w (hasDerivAt_exp w)).add
        ((hasDerivAt_id' w).const_mul c)).cexp) (exp_ne_zero _) using 1
    have := hn _ hw
    simp
    field_simp
    ring
  obtain ⟨w,hw,he,hc⟩ := stripeConst hr hR hp
  have hv : exp (u (w+period)) = exp (u w) := by
    unfold p at he
    rw [show exp (w+period) = exp w by simp [exp_add]] at he
    exact mul_left_cancel₀ (hn _ hw) ((div_eq_div_iff (exp_ne_zero _) (exp_ne_zero _)).mp he).symm
  obtain ⟨i,hi⟩ := exp_eq_exp_iff_exists_int.mp hv
  have eq : c = i := by
    simp only [u,exp_add,exp_two_pi_mul_I,mul_one] at hi
    apply mul_right_cancel₀ (show period ≠ 0 by simp [Real.pi_ne_zero])
    linear_combination hi
  subst c
  have hl := exp_log (show p w ≠ 0 from div_ne_zero (hn _ hw) (exp_ne_zero _))
  refine ⟨i,fun z => log (p w) + g z, analyticOnNhd_const.add ?_, fun z hz => ?_⟩
  · exact DifferentiableOn.analyticOnNhd (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt) open_hoop
  · have el := exp_log (hoop_ne hr hz)
    have ev := (div_eq_iff (exp_ne_zero _)).mp (hc (log z) (el.symm ▸ hz))
    rw [exp_add,hl]
    unfold u at ev
    rw [exp_add,exp_int_mul,el] at ev
    rw [ev]; ring

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
