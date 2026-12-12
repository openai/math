module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.Angle
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Disk
import OAI.Analysis.Harmonic.Poisson

/-!
# Thermal deficits on root tori

A proof tool toward *p-adic Schanuel* §8 and cognate parts of *Arithmetic estimates*. Non-TR.

The deck power trick for polydisk Poisson estimates, only requiring
**outer boundary** invariance. If all we know is a deck-invariant
improvement `g ≤ 0` to a price upper bound there, we still get an
improvement by (a calculable fraction of) the average of `g` on shrinking
to radius r **downstairs**. See `outer`.

* Push the improvement to a continuous one downstairs.
* One variable: find an approximate Poisson majorant as a real part,
  pull back by powering; inside, majorization follows by the thermal
  maximum principle. In particular zero tensors are fine. For
  radius r the kernel is bounded below and we get to use (1-r)/(1+r)
  of the (unweighted) mean improvement.
* Many variables: shrink the radii in turn and update the improvement
  downstairs accordingly; the overall mean after each step is that fraction
  of the previous by Fubini.

Credits: `pull` adapts Schanuel.ThermalPrice.Plurisubharmonic; `smooth` cf.
the *upper* Harnack estimate in PeriodBounds.HodgeBounds.AnnularComparison.AnnulusEstimates
(checking the other side and constant here). See PriceSelection Priors.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
open scoped OAI.Analysis.Harmonic

namespace FlagTests

open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Tensor
open MeasureTheory Real Metric

variable {X J : Type} [Fintype X] [Nonempty X] [Fintype J] {t : ℝ}

@[expose] public def loss (r : ℝ) := (1 + r) / (1 - r)

public theorem loss_pos {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : 0 < loss r :=
  div_pos (by positivity) (sub_pos.mpr h1)

private theorem smooth {r : ℝ} (hr : r < 1) {g : Circle → ℝ} (hc : Continuous g) (hn : ∀ w, g w ≤ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (closedBall 0 1) ∧
      (∀ w : Circle, g w ≤ (H w).re) ∧
      (∀ z, ‖z‖ ≤ r → (H z).re ≤ (∫ w, g w ∂OAI.Analysis.Harmonic.circleMeasure) / loss r + ε) := by
  let f : ℂ → ℝ := Function.extend (fun w : Circle => (w : ℂ)) g 0
  have hfg (w : Circle) : f w = g w := Subtype.val_injective.extend_apply _ _ _
  have hfc : ContinuousOn f (sphere 0 1) :=
    continuousOn_iff_continuous_domRestrict.mpr (hc.congr fun w => (hfg w).symm)
  obtain ⟨H, hH, b⟩ := OAI.Analysis.Harmonic.poisson.exists_analytic_closedBall zero_lt_one hfc he
  refine ⟨H, hH.differentiableOn, fun w => ?_, fun z hz => ?_⟩
  · rw [← hfg, ← OAI.Analysis.Harmonic.poisson.of_sphere (f := f) w.property]
    exact (b _ (sphere_subset_closedBall w.property)).1.le
  have hz' : z ∈ ball 0 1 := mem_ball_zero_iff.mpr (hz.trans_lt hr)
  refine (b _ (ball_subset_closedBall hz')).2.le.trans (add_le_add_left ?_ _)
  calc
    _ ≤ circleAverage ((loss r)⁻¹ • f) 0 1 := by
      rw [OAI.Analysis.Harmonic.poisson.of_ball hz']
      refine circleAverage_mono (OAI.Analysis.Harmonic.poisson.cInt hfc hz')
        ((hfc.const_smul _).circleIntegrable zero_le_one) ?_
      rw [abs_one]
      intro w hw
      have nw : ‖w‖ = 1 := by simpa [mem_sphere] using hw
      refine mul_le_mul_of_nonpos_right ?_ ((hfg ⟨w, hw⟩).trans_le (hn _))
      rw [poissonKernel_def, sub_zero, sub_zero, nw]
      have nz : 0 < ‖w-z‖ := by
        apply norm_pos_iff.mpr
        rw [sub_ne_zero]
        exact ne_of_apply_ne _ (nw.trans_gt (hz.trans_lt hr)).ne'
      rw [le_div_iff₀ (sq_pos_of_pos nz)]
      have upper : ‖w-z‖ ≤ 1 + r := (norm_sub_le w z).trans (add_le_add nw.le hz)
      have hr0 := (norm_nonneg z).trans hz
      calc
        _ ≤ (loss r)⁻¹ * (1+r)^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ nz.le upper _) (inv_nonneg.mpr (loss_pos hr0 hr).le)
        _ = 1^2 - r^2 := by rw [loss, inv_div]; field_simp; ring
        _ ≤ _ := by gcongr
    _ = _ := by
      rw [circleAverage_smul, OAI.Analysis.Harmonic.avg_eq_integral_one, smul_eq_mul, div_eq_inv_mul]
      simp_rw [hfg]

/-- One coordinate: pull back an analytic majorant by the deck power. -/
private theorem pull (P : Thermal t) (L : Layout Plane X)
    {F : ℂ → X → ℂ} (hf : DifferentiableOn ℂ F (closedBall 0 1))
    (n : ℕ) {r : ℝ} (hr : r < 1)
    {g : Circle → ℝ} (hc : Continuous g) (hn : ∀ w, g w ≤ 0)
    {c : ℝ}
    (h : ∀ w : Circle, P.ρ L (F w) ≤ exp (c + g (w ^ n)))
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hz' : ‖z ^ n‖ ≤ r) :
    P.ρ L (F z) ≤ exp (c + (∫ w, g w ∂OAI.Analysis.Harmonic.circleMeasure) / loss r) := by
  rcases le_or_gt (P.ρ L (F z)) 0 with b | b
  · exact b.trans (exp_pos _).le
  rw [← log_le_iff_le_exp b]
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨H, d, m, a⟩ := smooth hr hc hn he
  let f w := Complex.exp (-H (w ^ n) / (t:ℂ)) • F w
  have dm : DifferentiableOn ℂ (fun w => H (w ^ n)) (closedBall 0 1) := by
    refine d.comp (by fun_prop) (fun w hw => ?_)
    rw [mem_closedBall_zero_iff] at hw ⊢
    simpa [norm_pow] using (pow_le_one₀ (n := n) (norm_nonneg _) hw)
  have df : DiffContOnCl ℂ f (ball 0 1) :=
    (((dm.neg.div_const _).cexp.smul hf).mono closure_ball_subset_closedBall).diffContOnCl
  have iff (w) : P.ρ L (f w) ≤ exp c ↔ P.ρ L (F w) ≤ exp (c + (H (w ^ n)).re) := by
    unfold f
    rw [P.smul, Complex.norm_exp, Complex.div_ofReal_re, Complex.neg_re,
      rpow_def_of_pos (exp_pos _), log_exp, div_mul_cancel₀ _ P.tpos.ne',
      exp_neg, mul_comm, mul_inv_le_iff₀ (exp_pos _), exp_add]
  rw [add_assoc]
  refine le_trans ?_ (add_le_add_right (a _ hz') _)
  rw [log_le_iff_le_exp b, ← iff]
  refine P.disk L zero_lt_one df ?_ (mem_closedBall_zero_iff.mpr hz)
  intro u hu
  rw [iff]
  let w : Circle := ⟨u, hu⟩
  have := m (w ^ n)
  rw [Circle.coe_pow] at this
  exact (h w).trans (exp_le_exp.mpr (add_le_add_right this _))

open Function (update)

private def soft [DecidableEq J] (g : (J → Circle) → ℝ) (j : J) (r : ℝ) (u : J → Circle) :=
  (∫ w, g (update u j w) ∂OAI.Analysis.Harmonic.circleMeasure) / loss r

private theorem soft_props [DecidableEq J] {g : (J → Circle) → ℝ} (hg : Continuous g) (j : J)
    (r : ℝ) :
    Continuous (soft g j r) ∧
      ∫ u, soft g j r u ∂hue J = (∫ u, g u ∂hue J) / loss r := by
  let h : ((J → Circle) × Circle) →* (J → Circle) := {
    toFun x := update x.1 j x.2
    map_one' := Function.update_eq_self _ _
    map_mul' _ _ := Function.update_mul _ _ _ _ _ }
  have c : Continuous h := continuous_update _
  have p : MeasurePreserving h ((hue J).prod OAI.Analysis.Harmonic.circleMeasure) (hue J) :=
    MonoidHom.measurePreserving c (fun u => ⟨(u, u j), Function.update_eq_self _ _⟩)
      (by simp)
  have i := (hg.comp c).integrable_of_hasCompactSupport (μ := (hue J).prod OAI.Analysis.Harmonic.circleMeasure)
    (HasCompactSupport.of_compactSpace _)
  constructor
  · unfold soft
    apply Continuous.div_const
    rw [← Measure.restrict_univ (μ := OAI.Analysis.Harmonic.circleMeasure)]
    refine continuous_parametric_integral_of_continuous ?_ isCompact_univ
    exact hg.comp c
  · unfold soft
    rw [integral_div]
    congr 1
    refine (integral_prod _ i).symm.trans ?_
    exact (integral_map_of_stronglyMeasurable p.measurable hg.stronglyMeasurable).symm.trans
      (by rw [p.map_eq])

private def power (b : J → ℕ+) (u : J → Circle) (j : J) := u j ^ (b j : ℕ)

private theorem many (P : Thermal t) (L : Layout Plane X)
    {F : (J → ℂ) → X → ℂ} (hf : DifferentiableOn ℂ F {z | ∀ j, ‖z j‖ ≤ 1})
    (b : J → ℕ+) {g : (J → Circle) → ℝ} (hg : Continuous g) (hn : ∀ u, g u ≤ 0)
    {c : ℝ}
    (h : ∀ u : J → Circle, P.ρ L (F fun j => u j) ≤ exp (c + g (power b u)))
    {r : J → ℝ} (hr : ∀ j, r j < 1)
    {z : J → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) (hz' : ∀ j, ‖z j ^ (b j : ℕ)‖ ≤ r j) :
    P.ρ L (F z) ≤ exp (c + (∫ u, g u ∂hue J) / (∏ j, loss (r j))) := by
  classical
  let z' (s : Finset J) (u : J → Circle) (j : J) :=
    if j ∈ s then z j else (u j : ℂ)
  -- Shrink on coordinate set s, retaining some deck-invariant upper bound G.
  have stage (s : Finset J) : ∃ G : (J → Circle) → ℝ, Continuous G ∧ (∀ u, G u ≤ 0) ∧
      (∫ u, G u ∂hue J) = (∫ u, g u ∂hue J) / (∏ j ∈ s, loss (r j)) ∧
      (∀ u, P.ρ L (F (z' s u)) ≤ exp (c + G (power b u))) := by
    induction s using Finset.induction with
    | empty => exact ⟨g, hg, hn, by simp, by simpa [z'] using h⟩
    | @insert j s hj ih =>
      obtain ⟨G, hG, g0, a, o⟩ := ih
      obtain ⟨hG', a'⟩ := soft_props hG j (r j)
      have lp := loss_pos ((norm_nonneg _).trans (hz' j)) (hr j)
      refine ⟨soft G j (r j), hG', fun _ =>
        div_nonpos_of_nonpos_of_nonneg (integral_nonpos fun _ => g0 _) lp.le, ?_, ?_⟩
      · rw [a', a, div_div, Finset.prod_insert hj, mul_comm]
      intro u
      let i := update (z' s u) j
      have hi : DifferentiableOn ℂ (F ∘ i) (closedBall 0 1) := by
        refine hf.comp ?_ (fun w hw k => ?_)
        · refine differentiableOn_pi.mpr fun k => ?_
          by_cases e : k = j
          · simpa [i, e] using! differentiableOn_id
          · simp [i, e]
        · rw [mem_closedBall_zero_iff] at hw
          by_cases e : k = j
          · simpa [i, e]
          · simp only [i, Function.update_of_ne e, z']
            split
            · exact hz _
            · simp
      rw [show z' (insert j s) u = i (z j) by
        ext1 k
        by_cases e : k = j <;> simp [z', i, e]]
      have hc : Continuous (fun w => G (update (power b u) j w)) :=
        hG.comp ((continuous_update (A := fun _ => Circle) j).comp
          (f := fun w => (power b u, w)) (by fun_prop))
      refine pull P L hi (b j : ℕ) (hr j) hc (fun _ => g0 _) ?_ (hz j) (hz' j)
      intro w
      rw [Function.comp_apply, show i w = z' s (update u j w) by
        ext1 k
        by_cases e : k = j <;> simp [e, i, z', hj]]
      rw [show update (power b u) j (w ^ (b j : ℕ)) = power b (update u j w) by
        ext1 k
        by_cases e : k = j <;> simp [e, power]]
      exact o _
  obtain ⟨G, hG, _, a, o⟩ := stage Finset.univ
  obtain ⟨u, hu⟩ := exists_le_integral (μ := hue J) (hG.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
  rw [a] at hu
  refine le_trans ?_ (exp_le_exp.mpr (add_le_add_right hu _))
  have e : power b (hueRoot b u) = u := funext fun j => phaseRoot_pow _ _
  simpa [e, z'] using o (hueRoot b u)

public theorem outer (P : Thermal t) (L : Layout Plane X)
    {F : (J → ℂ) → X → ℂ} (hf : DifferentiableOn ℂ F {z | ∀ j, ‖z j‖ ≤ 1})
    (b : J → ℕ+) {g : (J → Circle) → ℝ} (hg : Continuous g) (hn : ∀ u, g u ≤ 0)
    (deck : ∀ u v, (∀ j, u j ^ (b j : ℕ) = v j ^ (b j : ℕ)) → g u = g v)
    {c : ℝ}
    (h : ∀ u : J → Circle, P.ρ L (F fun j => u j) ≤ exp (c + g u))
    {r : J → ℝ} (hr : ∀ j, r j < 1)
    {z : J → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) (hz' : ∀ j, ‖z j ^ (b j : ℕ)‖ ≤ r j) :
    P.ρ L (F z) ≤ exp (c + (∫ u, g u ∂hue J) / (∏ j, loss (r j))) := by
  let f u := g (hueRoot b u)
  have e (u) : f (power b u) = g u := deck _ _ fun j => phaseRoot_pow _ _
  have hf' : Continuous f := by
    have pc : Continuous (power b) := continuous_pi fun j => (continuous_apply j).pow _
    rw [(pc.isClosedMap.isQuotientMap pc (fun u =>
      ⟨hueRoot b u, funext fun j => phaseRoot_pow _ _⟩)).continuous_iff]
    exact hg.congr fun u => (e u).symm
  have mp : MeasurePreserving (power b) (hue J) (hue J) := hue_pow b
  have eq := integral_map_of_stronglyMeasurable (μ := hue J) mp.measurable hf'.stronglyMeasurable
  simp only [mp.map_eq, e] at eq
  rw [← eq]
  exact many P L hf b hf' (fun _ => hn _) (fun u => by rw [e]; exact h u) hr hz hz'

end FlagTests

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
