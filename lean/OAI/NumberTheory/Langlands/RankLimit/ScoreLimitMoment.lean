module

public import OAI.NumberTheory.Langlands.RankLimit.ScoreWeakRep
import OAI.NumberTheory.Langlands.ScoreWeak
import OAI.MeasureTheory.Langlands.WeakScaled.WeakIntegral
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Moment convergence for score limits

We use weak convergence of pair laws and the subsidy principle for nonnegative weights.

* For two weak representatives, integrals of continuous subquadratic functions converge,
  in particular first moments and L¹ distances. L² distances are lower semicontinuous.
* For one strong and one weak representative the pairing converges.
* For two strong representatives there is convergence also for continuous quadratically
  bounded functions. L² distances converge.
-/

public section

open Filter MeasureTheory Topology

namespace OAI.NumberTheory.Langlands.RankLimit

open MeasureTheory.Langlands

section

variable {N : Type*} [CompleteLattice N] [Ranked N] [CutOK N] (F G : Score2 N)

private lemma int_fst :
    Integrable (fun x => x.1 ^ 2) (F.pairLaw G) := by
  rw [← Score.law_pairGrid]
  exact (F.realizes_fst G).l2_iff.mp F.l2

private lemma int_snd :
    Integrable (fun x => x.2 ^ 2) (F.pairLaw G) := by
  rw [← Score.law_pairGrid]
  exact (F.realizes_snd G).l2_iff.mp G.l2

private lemma sq_fst : (∫ x, x.1 ^ 2 ∂F.pairLaw G) = F.pair F := by
  simpa only [Score.law_pairGrid, sq] using
    ((F.realizes_fst G).pair (F.realizes_fst G)).symm

private lemma sq_snd : (∫ x, x.2 ^ 2 ∂F.pairLaw G) = G.pair G := by
  simpa only [Score.law_pairGrid, sq] using
    ((F.realizes_snd G).pair (F.realizes_snd G)).symm

private lemma sq_sum :
    (∫ x, x.1 ^ 2 + x.2 ^ 2 ∂F.pairLaw G) = F.pair F + G.pair G := by
  rw [integral_add (int_fst F G) (int_snd F G), sq_fst F G, sq_snd F G]

end

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {R : RankLimit U L c M}
  {f g : ∀ i, Score2 (L i)} {F G : Score2 M}

section

variable (f g F G)

private lemma wf :
    WeakScaled.Weight (fun i => (f i).pairLaw (g i)) (F.pairLaw G) (fun x => x.1 ^ 2) :=
  ⟨continuous_fst.pow 2, fun _ => sq_nonneg _, fun _ => int_fst .., int_fst ..⟩

private lemma ws :
    WeakScaled.Weight (fun i => (f i).pairLaw (g i)) (F.pairLaw G) (fun x => x.2 ^ 2) :=
  ⟨continuous_snd.pow 2, fun _ => sq_nonneg _, fun _ => int_snd .., int_snd ..⟩

end

omit [CutOK M] in
private lemma bounded_sum (hf : R.WeakRep f F) (hg : R.WeakRep g G) :
    ∃ B, ∀ᶠ i in U.f, c i * (∫ x, x.1^2 + x.2^2 ∂(f i).pairLaw (g i)) ≤ B := by
  obtain ⟨u, hu⟩ := hf.sl2Bounded
  obtain ⟨v, hv⟩ := hg.sl2Bounded
  refine ⟨u+v, ?_⟩
  filter_upwards [hu, hv] with i hi hj
  rw [sq_sum _ _, mul_add]
  exact add_le_add hi hj

variable {p : ℝ × ℝ → ℝ}

lemma WeakRep.subquadratic (hf : R.WeakRep f F) (hg : R.WeakRep g G)
    (hc : Continuous p)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x, |p x| ≤ C + ε * (x.1^2 + x.2^2)) :
    Tendsto (fun i => c i * ∫ x, p x ∂(f i).pairLaw (g i)) U.f
      (𝓝 (∫ x, p x ∂F.pairLaw G)) := by
  have w := hf.hasScore.weak_pairLaw hg.hasScore
  apply w.subsidy ((wf f g F G).add (ws f g F G)) (bounded_sum hf hg)
    WeakScaled.Weight.one (w.integral_const 1) hc
  simpa only [mul_one]

private lemma young {ε : ℝ} (h : 0 < ε) (x y : ℝ) :
    |x*y| ≤ (4*ε)⁻¹ * x^2 + ε * y^2 := by
  rw [inv_mul_eq_div, ← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < 4 * ε)]
  rcases le_total 0 (x*y) with hp | hp
  · rw [abs_of_nonneg hp]
    linarith only [sq_nonneg (x - 2*ε*y)]
  · rw [abs_of_nonpos hp]
    linarith only [sq_nonneg (x + 2*ε*y)]

lemma WeakRep.tendsto_d1 (hf : R.WeakRep f F) (hg : R.WeakRep g G) :
    Tendsto (fun i => c i * (f i).d1 (g i)) U.f (𝓝 (F.d1 G)) := by
  apply hf.subquadratic hg (continuous_fst.sub continuous_snd).abs
  intro ε hε
  refine ⟨2 * (4*ε)⁻¹, fun x => ?_⟩
  rw [abs_abs]
  refine (abs_sub _ _).trans ?_
  have a := young hε 1 x.1
  have b := young hε 1 x.2
  rw [one_mul] at a b
  linarith only [a,b]

lemma WeakRep.tendsto_mean (hf : R.WeakRep f F) :
    Tendsto (fun i => c i * (f i).mean) U.f (𝓝 F.mean) := by
  have hd : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ × ℝ, |x.1| ≤ C + ε * (x.1^2 + x.2^2) := by
    intro ε hε
    refine ⟨(4*ε)⁻¹, fun x => ?_⟩
    have a := young hε 1 x.1
    rw [one_mul] at a
    linarith only [a, mul_nonneg hε.le (sq_nonneg x.2)]
  rw [(F.realizes_fst F).mean, Score.law_pairGrid]
  refine (hf.subquadratic hf continuous_fst hd).congr (fun i => ?_)
  rw [((f i).realizes_fst (f i)).mean, Score.law_pairGrid]

lemma Rep.tendsto_pair_weak (hf : R.Rep f F) (hg : R.WeakRep g G) :
    Tendsto (fun i => c i * (f i).pair (g i)) U.f (𝓝 (F.pair G)) := by
  refine (hf.hasScore.weak_pairLaw hg.hasScore).subsidy
    (ws f g F G) ?_ (wf f g F G) ?_ (continuous_fst.mul continuous_snd) ?_
  · simpa only [sq_snd, UFrame.SL2Bounded] using hg.sl2Bounded
  · simpa only [sq_fst] using hf.moment
  · intro ε hε
    exact ⟨_, fun x => young hε _ _⟩

lemma Rep.tendsto_pair (hf : R.Rep f F) (hg : R.Rep g G) :
    Tendsto (fun i => c i * (f i).pair (g i)) U.f (𝓝 (F.pair G)) :=
  hf.tendsto_pair_weak hg.weak

lemma Rep.quadratic (hf : R.Rep f F) (hg : R.Rep g G)
    (hc : Continuous p)
    (hd : ∃ C : ℝ, ∀ x, |p x| ≤ C * (1 + (x.1^2 + x.2^2))) :
    Tendsto (fun i => c i * ∫ x, p x ∂(f i).pairLaw (g i)) U.f
      (𝓝 (∫ x, p x ∂F.pairLaw G)) := by
  have w := hf.hasScore.weak_pairLaw hg.hasScore
  have s := (wf f g F G).add (ws f g F G)
  refine w.subsidy s (bounded_sum hf.weak hg.weak) (WeakScaled.Weight.one.add s) ?_ hc ?_
  · rw [integral_add (integrable_const _) s.integ_lim, sq_sum]
    refine ((w.integral_const 1).add (hf.moment.add hg.moment)).congr (fun i => ?_)
    rw [integral_add (integrable_const _) (s.integ i), sq_sum, mul_add, mul_add]
  · intro ε hε
    obtain ⟨C,hC⟩ := hd
    exact ⟨C, fun x => (hC x).trans (le_add_of_nonneg_right (by positivity))⟩

lemma HasScore.lower_d2 {F G : Score M} (hf : R.HasScore (fun i => f i) F)
    (hg : R.HasScore (fun i => g i) G)
    {r : ℝ} (hr : r < F.d2 G) :
    ∀ᶠ i in U.f, r < Real.sqrt (c i) * (f i).d2 (g i) := by
  rcases lt_or_ge r 0 with h | h
  · exact .of_forall fun i =>
      h.trans_le (mul_nonneg (Real.sqrt_nonneg _) (Score.d2_nonneg ..))
  have hsq := pow_lt_pow_left₀ hr h (by decide : 2 ≠ 0)
  rw [Score.d2_sq_eq_integral] at hsq
  have hi (i) : Integrable (fun p => (p.1 - p.2)^2) ((f i).pairLaw (g i)) := by
    rw [← Score.law_pairGrid]
    exact ((((f i).realizes_fst (g i)).memLp (f i).l2).sub
      (((f i).realizes_snd (g i)).memLp (g i).l2)).integrable_sq
  have he := (hf.weak_pairLaw hg).lower_eventually
    ((continuous_fst.sub continuous_snd).pow 2) (fun _ => sq_nonneg _) hi hsq
  filter_upwards [R.nonneg, he] with i hi hei
  by_contra! hle
  have hle' := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Score.d2_nonneg ..)) hle 2
  rw [mul_pow, Real.sq_sqrt hi, Score.d2_sq_eq_integral] at hle'
  exact hei.not_ge hle'

lemma WeakRep.lower_d2 (hf : R.WeakRep f F) (hg : R.WeakRep g G)
    {r : ℝ} (hr : r < F.d2 G) :
    ∀ᶠ i in U.f, r < Real.sqrt (c i) * (f i).d2 (g i) :=
  hf.hasScore.lower_d2 hg.hasScore hr

lemma Rep.tendsto_d2_sq (hf : R.Rep f F) (hg : R.Rep g G) :
    Tendsto (fun i => c i * ((f i).d2 (g i)) ^ 2) U.f (𝓝 ((F.d2 G) ^ 2)) := by
  rw [Score.d2_sq F.l2 G.l2]
  refine ((hf.moment.add hg.moment).sub
    ((hf.tendsto_pair hg).const_mul 2)).congr (fun i => ?_)
  rw [Score.d2_sq (f i).l2 (g i).l2]
  ring

lemma Rep.tendsto_d2 (hf : R.Rep f F) (hg : R.Rep g G) :
    Tendsto (fun i => Real.sqrt (c i) * (f i).d2 (g i)) U.f (𝓝 (F.d2 G)) := by
  have h := (hf.tendsto_d2_sq hg).sqrt
  rw [Real.sqrt_sq (Score.d2_nonneg ..)] at h
  refine h.congr' ?_
  filter_upwards [R.nonneg] with i hi
  rw [Real.sqrt_mul hi, Real.sqrt_sq (Score.d2_nonneg ..)]

end OAI.NumberTheory.Langlands.RankLimit
