module

public import OAI.Yamabe.MetricCollapse.Positivity
import OAI.Yamabe.Manifolds.Gram.Trace
import OAI.Yamabe.Manifolds.Space.Local

/-!
A moving frame normalizes the collapsing metric and controls the rescaled cometric.
-/

namespace OAI

set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.MetricCollapse

open Manifolds Filter Topology ContinuousLinearMap
open scoped Yamabe.NormedInstances

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Submodule ℝ E} {s : FamilyField E} {x : E} {p : Prop}

variable {I : Type} {l : Ultrafilter I}

/-- Normalizing frames at points `y i` and times `n i`. Reading the
estimates colloquially as boundedness:

* `h` is the pointwise map to the reference geometry, of potentially
  linear growth;
* its inverse is bounded modulo verticals;
* see `MovingFrame.converges_exponential_direction` below for control of each boosted vector by
  cometric comparison. -/
structure MovingFrame (l : Ultrafilter I) (V : Submodule ℝ E) (s : FamilyField E)
    (n : I → ℕ) (y : I → E) (g : Gram E) where
  h : I → E →L[ℝ] E
  transverseInverse : I → E →L[ℝ] E
  iso : ∀ᶠ i in (l : Filter I), IsGramIso (s (y i) (n i) 1).metric g (h i)
  push : ∀ᶠ i in (l : Filter I), (s (y i) (n i) 1).push (h i) = g.inverse
  inverse_sub_mem (i : I) (v : E) : (h i).inverse v - transverseInverse i v ∈ V
  converges_rescaled_frame : ∃ z, Tendsto (fun i => rate (n i) • h i) l (𝓝 z)
  converges_transverseInverse : ∃ z, Tendsto transverseInverse l (𝓝 z)

variable [FiniteDimensional ℝ E]

/-! ## Compactness lemmas -/

/-- Rescaling criterion: convergence holds unless there is escape to infinity
in some direction. Proved by jointly normalizing numerator and denominator
and taking the ultralimit on the sphere. -/
private lemma converges_of_no_escape {f : I → E}
    (h : ∀ (r : I → ℝ) (x : E), Tendsto r l (𝓝 0) →
      Tendsto (fun i => r i • f i) l (𝓝 x) → x = 0) :
    ∃ x, Tendsto f l (𝓝 x) := by
  let r (i : I) := ‖((1 : ℝ), f i)‖⁻¹
  have hne (i : I) : ((1 : ℝ), f i) ≠ 0 := fun e => one_ne_zero (congrArg Prod.fst e)
  obtain ⟨⟨a, x⟩, hm, hx⟩ := (isCompact_sphere (0 : ℝ × E) 1).ultrafilter_le_nhds
    (l.map fun i => (r i, r i • f i)) (le_principal_iff.mpr <| mem_map'.mpr <|
      Eventually.of_forall fun i => mem_sphere_zero_iff_norm.mpr (by
        simpa only [r, Prod.smul_mk, smul_eq_mul, mul_one] using!
          norm_smul_inv_norm (𝕜 := ℝ) (hne i)))
  change Tendsto _ _ _ at hx
  have ha : a ≠ 0 := by
    rintro rfl
    rw [h r x hx.fst_nhds hx.snd_nhds] at hm
    simp at hm
  exact ⟨a⁻¹ • x, ((hx.fst_nhds.inv₀ ha).smul hx.snd_nhds).congr fun i =>
    inv_smul_smul₀ (inv_ne_zero (norm_ne_zero_iff.mpr (hne i))) _⟩

/-- Suppose linear maps push a family of cometrics (converging to a positive
cometric) to a family that is bounded above on each covector.
Then the linear maps converge. -/
private lemma converges_of_push {q : I → Cometric E} {q₀ : Cometric E}
    {A : I → E →L[ℝ] E} (hq : Tendsto q l (𝓝 q₀)) (hp : q₀.PositiveDefinite)
    (hA : ∀ u : E →L[ℝ] ℝ, ∃ b : I → ℝ, ∃ b₀, Tendsto b l (𝓝 b₀) ∧
      ∀ᶠ i in (l : Filter I), u ((q i).push (A i) u) ≤ b i) :
    ∃ z, Tendsto A l (𝓝 z) := by
  apply converges_of_no_escape
  intro r z hr hz
  have kill (u : E →L[ℝ] ℝ) : u ∘L z = 0 := by
    obtain ⟨b, b₀, hb, hle⟩ := hA u
    suffices u (q₀.push z u) ≤ 0 by
      exact not_ne_iff.mp fun h => this.not_gt (hp.pos h)
    have h1 : Tendsto (fun i => (q i).push (r i • A i)) l (𝓝 (q₀.push z)) :=
      ((Cometric.contDiff_push (n := 0)).continuous.tendsto _).comp (hz.prodMk_nhds hq)
    rw [← show (0 : ℝ) ^ 2 * b₀ = 0 by simp]
    have hc : Continuous (fun q : Cometric E => u (q u)) :=
      continuous_const.clm_apply (continuous_id'.clm_apply continuous_const)
    apply le_of_tendsto_of_tendsto ((hc.tendsto _).comp h1) ((hr.pow 2).mul hb)
    filter_upwards [hle] with i hi
    rw [Function.comp_apply, Cometric.smul_push, smul_apply, map_smul]
    exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)
  refine ext fun v => SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) (fun u => ?_)
  change (u ∘L z) v = _
  rw [kill]; rfl

/-! ## Constructing frames -/

variable {y : I → E} {g : Gram E}

/-- Construct the frames, along any convergent points and any times
(typically tending to infinity). -/
lemma LocalDecomposition.exists_frame (ht : LocalDecomposition V s x p)
    (hh : InitiallyPositive (s x)) (n : I → ℕ)
    (hy : Tendsto y l (𝓝 x)) (hg : IsGram g) :
    Nonempty (MovingFrame l V s n y g) := by
  let h (i : I) := Classical.epsilon (IsGramIso (s (y i) (n i) 1).metric g)
  have hev : ∀ᶠ i in (l : Filter I), LocalDecomposition V s (y i) p := hy.eventually ht.eventually
  have hp : ∀ᶠ i in (l : Filter I), (s (y i) (n i) 1).PositiveDefinite := by
    filter_upwards [hev, hy.eventually (ht.eventually_initiallyPositive hh)] with i ht' hh'
    exact ht'.positiveDefinite hh' _
  have iso : ∀ᶠ i in (l : Filter I), IsGramIso (s (y i) (n i) 1).metric g (h i) :=
    hp.mono fun _ hi => Classical.epsilon_spec (hi.metric.exists_iso hg rfl)
  have push : ∀ᶠ i in (l : Filter I), (s (y i) (n i) 1).push (h i) = g.inverse := by
    filter_upwards [hp, iso] with i hi iso'
    simpa only [hi.inverse_metric] using iso'.push_inverse hi.metric

  obtain ⟨W, hW⟩ := V.exists_isCompl
  let P := (W.projection V hW.symm).toContinuousLinearMap
  have hq : Tendsto (fun i => s (y i) 0 1) l (𝓝 (s x 0 1)) :=
    (ht.smoothAt 0 1).continuousAt.tendsto.comp hy

  refine ⟨⟨h, fun i => P ∘L (h i).inverse, iso, push,
    fun _ _ => Submodule.sub_projection_mem hW.symm _, ?_, ?_⟩⟩
  · -- CompactPushout the initial cometric by h and use the general polynomial lower bound.
    apply converges_of_push hq hh.pos_zero
    intro u
    obtain ⟨K, hK⟩ := ht.lower_bound.exists
    refine ⟨_, K ^ 2 * u (g.inverse u), tendsto_const_nhds, ?_⟩
    filter_upwards [hy.eventually hK, push] with i hl he
    rw [Cometric.smul_push, smul_apply, map_smul, ← he]
    exact hl (n i) (u ∘L h i)
  · -- CompactPushout the reference cometric by the inverse frame followed by P.
    -- Use the horizontal upper bound to compare with the initial
    -- cometric pushed by P.
    apply converges_of_push tendsto_const_nhds hg.pos_inverse
    intro u
    let w := u ∘L P
    have hw (v) (hv : v ∈ V) : w v = 0 := by
      have hPv : P v = 0 := Submodule.projection_apply_of_mem_right hW.symm hv
      simp [w, hPv]
    have hc : Continuous (fun q : Cometric E => w (q w)) :=
      continuous_const.clm_apply (continuous_id'.clm_apply continuous_const)
    refine ⟨_, _, (hc.tendsto _).comp hq, ?_⟩
    filter_upwards [hev, iso, push] with i ht' iso' he
    rw [← he, Cometric.push_push, comp_assoc, iso'.isInvertible.inverse_comp_self, comp_id]
    exact ht'.upper_bound (n i) hw

/-! ## Boosted vectors -/

private lemma exponentialTerm_bound {X e a C : ℝ} (r : ℝ) (N : ℕ)
    (h : ((Real.exp (2 * e) - 1) * a) * X ^ 2 ≤ C) :
    a * (r * ((rate N * Real.exp e) * X)) ^ 2 ≤
      r ^ 2 * (|C| + a * (rate N * X) ^ 2) := by
  calc
    _ = r ^ 2 * (rate N ^ 2 * (((Real.exp (2 * e) - 1) * a) * X ^ 2)
        + a * (rate N * X) ^ 2) := by rw [two_mul, Real.exp_add]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left (h.trans (le_abs_self _)) (sq_nonneg _)).trans
        (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (rate_pos N).le (rate_le_one N)))

/-- Each boosted vector, scaled exponentially, still grows at most
linearly when expressed in the normalizing frames.

Uses just domination of the exponential term by the total cometric
and positivity of the limiting prefactor. -/
lemma MovingFrame.converges_exponential_direction {n : I → ℕ} (F : MovingFrame l V s n y g)
    (v : E) {a b : I → ℝ} {a₀ : ℝ} (ha : Tendsto a l (𝓝 a₀)) (hpos : 0 < a₀)
    (hle : ∀ᶠ i in (l : Filter I), ∀ u : E →L[ℝ] ℝ,
      u (CometricFamily.exponentialTerm v (a i) (b i) (n i) 1 u) ≤ u (s (y i) (n i) 1 u)) :
    ∃ z, Tendsto (fun i => (rate (n i) * Real.exp (n i * b i)) • F.h i v) l (𝓝 z) := by
  apply converges_of_no_escape
  intro r z hr hz
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro u
  suffices a₀ * u z ^ 2 ≤ 0 by
    exact not_ne_iff.mp (fun h => this.not_gt (mul_pos hpos (sq_pos_of_ne_zero h)))
  obtain ⟨A, hA⟩ := F.converges_rescaled_frame
  have hc : Continuous (fun A : E →L[ℝ] E => u (A v)) :=
    continuous_const.clm_apply (continuous_id'.clm_apply continuous_const)
  have hl := ha.mul (((u.continuous.tendsto _).comp hz).pow 2)
  have hu := (hr.pow 2).mul ((tendsto_const_nhds (x := |u (g.inverse u)|)).add
    (ha.mul (((hc.tendsto _).comp hA).pow 2)))
  rw [zero_pow (by decide), zero_mul] at hu
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards [F.push, hle] with i he hi
  simp only [Function.comp_apply, smul_apply, map_smul, smul_eq_mul]
  apply exponentialTerm_bound
  have hi' :
      (u ∘L F.h i) (CometricFamily.exponentialTerm v (a i) (b i) (n i) 1 (u ∘L F.h i)) ≤ u (g.inverse u) := by
    rw [← he]
    exact hi (u ∘L F.h i)
  simpa [CometricFamily.exponentialTerm, sq, mul_assoc] using hi'

end Yamabe.MetricCollapse

end

end OAI
