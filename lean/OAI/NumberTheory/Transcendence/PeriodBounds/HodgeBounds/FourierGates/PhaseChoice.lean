module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Cascade
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PrescribedBranch
public import OAI.NumberTheory.Transcendence.VolumeComparison.Probability
public import OAI.NumberTheory.Transcendence.VolumeComparison.Tint
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PrescribedBranchOps

/-!
# Choosing a successful initial phase for distance comparison

For the fixed scales (e.g. k,n) and one realization slot. The
continuous function to average is already in the cloud. For each finite
index choose an initial phase so that

1. the tests are successful there;
2. a certain *finite* mean over the fan is small there.

This slightly streamlines *Arithmetic estimates* §14 (`sec:K6phases`); no circle
quadrature needed when passing the bound to the limiting array.
For (2) use Markov.
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch MeasureTheory Filter Topology VolumeComparison
open scoped BigOperators OAI.Analysis.Harmonic

local notation "α" => hue Bool

private lemma ci {f : Spin → ℝ} (h : Continuous f) : Integrable f α :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma mean_bound {X : Type} [Fintype X] [Nonempty X]
    {C : ℝ} {f : X → Spin → ℝ}
    (h : ∀ x, Continuous (f x) ∧ ∫ t, f x t ∂α ≤ C) :
    Continuous (fun t => 𝔼 x, f x t) ∧ ∫ t, (𝔼 x, f x t) ∂α ≤ C := by
  constructor
  · simp only [Finset.expect_eq_sum_div_card]
    exact (continuous_finsetSum _ (fun _ _ => (h _).1)).div_const _
  · simp_rw [Finset.expect_eq_sum_div_card]
    rw [integral_div, integral_finsetSum _ (fun x _ => ci (h x).1),
      ← Finset.expect_eq_sum_div_card]
    exact (Finset.expect_le_expect (fun x _ => (h x).2)).trans_eq (by simp)

variable {ι K : Type} [Field K] (a : PrescribedBranch K) (w : Board ι)
variable {u : Ultrafilter ι} (ω : Circle)

private lemma finite_mean {ε : ℝ} (he : 0 < ε)
    {f : Spin → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t)
    (h : ∫ t, f t ∂α ≤ 4*ε^2)
    (i : ι) {P : Spin → Prop} (hp : HP α (1/2) P) :
    ∃ t, P t ∧ (𝔼 l, 𝔼 j, f (a.ang w ω t i l j)) < (3*ε)^2 := by
  let g (t) := 𝔼 l, 𝔼 j, f (a.ang w ω t i l j)
  have hg : Continuous g ∧ ∫ t, g t ∂α ≤ 4*ε^2 :=
    mean_bound (fun l => mean_bound (fun j =>
      ⟨hf.comp (continuous_id.mul continuous_const),
        (integral_mul_right_eq_self f _).trans_le h⟩))
  have gn : 0 ≤ᵐ[α] g := .of_forall fun _ =>
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => hf0 _
  refine (hp.and (HP.markov gn (ci hg.1) (by positivity) hg.2)).exists ?_
  have k : 4 * ε^2 / (3 * ε)^2 = 4/9 := by field_simp; ring
  rw [k]
  norm_num

lemma breeze {ε : ℝ} (he : 0 < ε)
    {d : Spin → ℝ} (hd : Continuous d) (h : ∫ t, d t ^ 2 ∂α ≤ ε^2)
    {P : ι → Spin → Prop} (hp : ∀ᶠ i in u, HP α (1/2) (P i)) :
    ∃ (t : ι → Spin) (θ : Spin) (c : ℝ), (∀ᶠ i in u, P i (t i)) ∧
      Tendsto t u (𝓝 θ) ∧
      Cascade (Mean u a.array) (Mean u w.all)
        (fun l j => 2 * (ε^2 + (d (a.angLim w u ω θ l j))^2)) c ∧
      c ≤ (3*ε)^2 := by
  let f t := 2 * (ε^2 + (d t)^2)
  have hf : Continuous f := by unfold f; fun_prop
  have k : ∫ t, f t ∂α ≤ 4*ε^2 := by
    have d2 : Continuous (fun t => d t ^ 2) := by fun_prop
    rw [integral_const_mul, integral_add (integrable_const _) (ci d2)]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  obtain ⟨t,ht⟩ := (hp.mono fun i hi =>
    finite_mean a w ω he hf (fun _ => by positivity) k i hi).choice
  have ht' : Tendsto t u (𝓝 (limUnder (u : Filter ι) t)) := (u.map t).le_nhds_lim
  obtain ⟨c,hc,l⟩ := nested_mean (fun i l j => f (a.ang w ω (t i) i l j)) _
    (fun l j => (hf.tendsto _).comp (a.ang_tendsto w _ _ ht' l j))
  exact ⟨_,_,_, ht.mono (fun _ => And.left), ht', hc,
    le_of_tendsto l (ht.mono fun _ hi => hi.2.le)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
