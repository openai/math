module
public import OAI.NumberTheory.ShaAV.MX.RI.WordKit
public import OAI.NumberTheory.ShaAV.MX.Path.Kit
public import OAI.NumberTheory.ShaAV.Metric.API
public import OAI.NumberTheory.ShaAV.NN.Theory
import OAI.NumberTheory.ShaAV.MX.Eval.Budget
import OAI.NumberTheory.ShaAV.Analytic.Algebra
import OAI.NumberTheory.ShaAV.MX.RI.Axis
import OAI.NumberTheory.ShaAV.MX.RI.Dense
import OAI.NumberTheory.ShaAV.MX.RI.Words

/-!
# Word interpolation at the origin

Here we install the arithmetic alphabet (coordinate series) and
apply the dense packet theorem. We use:

* Gauss and rationality of coordinate series (via admissibility);
* linear parameters and a normalized coordinate so the series span
  1 and the formal variables;
* packet surjectivity to get axis interpolation over the fixed
  definition field, including locally integral interpolation;
* a fixed slack for pole coefficients.

The conclusion is `WordKit`, which is then used for interpolation
on grids.
-/

namespace SAV.MX

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter MvPowerSeries RI

variable [NNData] (X : AV) (F : Amb) (S : Set Nat.Primes)

private def letters : Alphabet X.ι (Fin X.g) :=
  ⟨F, S, (X.param.arc 0).coord⟩

private lemma last_weight [NeZero X.g] :
    ∃ z, X.wt = Taylor.weights z X.e := by
  have hp := NeZero.pos X.g
  refine ⟨⟨X.g-1, by omega⟩, ?_⟩
  funext i
  rw [AV.wt, Taylor.weights_apply]
  simp only [Fin.ext_iff, show i.val + 1 = X.g ↔ i.val = X.g - 1 by omega]

variable {X F S} {z : Fin X.g}

private lemma axis_ri (hw : X.wt = Taylor.weights z X.e)
    {P : ℂ → Prop} (h0 : P 0) (h : X.JetSurj P) (r : ℕ) :
    HasRI P ((letters X F S).axisMat z (r+X.jetSlack) (r*X.e)) := by
  apply HasRI.of_columns
  intro j
  obtain ⟨f,hf,hp,he⟩ := h r (Finsupp.single z j.val)
  obtain ⟨q,hq,rfl⟩ := exists_words P h0 hf hp
  refine ⟨q,hq,fun i ↦ ?_⟩
  specialize he (Finsupp.single z i.val) (by
    rw [hw, Alphabet.wt_axis]
    exact Nat.le_of_lt_succ i.isLt)
  simp only [map_sum, map_smul, map_prod, MvPolynomial.aeval_X, smul_eq_mul,
    (Finsupp.single_injective _).eq_iff, Fin.val_inj] at he
  rw [← he]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm ..

private lemma coord_integral {C : ℝ} (h : (letters X F S).Basis C)
    {p : Nat.Primes} (hp : p ∉ S) (v : Pad p) (i : X.ι) (d : Fin X.g →₀ ℕ) :
    ‖v (coeff d ((X.param.arc 0).coord i))‖ ≤ 1 := by
  simpa [letters, World.v_fin] using (h.words 1 (fun _ ↦ i) d).integral v hp

private lemma axis [NumberField F] [NNTheory] (hF : X.Defined F)
    (hw : X.wt = Taylor.weights z X.e)
    (hS : S.Finite) (hgood : ∀ p ∉ S, X.GoodJet p)
    {C : ℝ} (h : (letters X F S).Basis C) :
    ∃ L, (letters X F S).Axis z X.e X.jetSlack C L := by
  letI : NumberField (letters X F S).K := ‹NumberField F›
  apply h.axis hS
  · exact axis_ri hw F.zero_mem (X.jetSurj hF)
  · intro r p hp v
    have hv := hgood p hp v (coord_integral h hp v) F hF
    simp only [World.v_fin]
    exact axis_ri hw ⟨F.zero_mem, by simp⟩ hv r

private def denominator (X : AV) (b : X.ι → ℂ) : MvPowerSeries (Fin X.g) ℂ :=
  ∑ i, C (b i) * (X.param.arc 0).coord i

private lemma to_ri {K : Amb} {b : X.ι → ℂ} (hb : Pole X K b)
    {n N : ℕ} {c : ℝ}
    (h : ∀ d, (letters X K S).Jet n c X.wt N (monomial d 1 * denominator X b ^ n)) :
    HasRI (Short K S c) (wordEval X b (X.param.arc 0) n N) := by
  have hc : constantCoeff (denominator X b) ≠ 0 := by
    have hz := hb.zero
    unfold dotProduct at hz
    simp [denominator, hz]
  apply HasRI.of_columns
  intro j
  obtain ⟨_,⟨q,hq,rfl⟩,he⟩ := h j.val
  refine ⟨q,hq,?_⟩
  have hh := congrArg (· * Taylor.cut X.wt N ((denominator X b)⁻¹ ^ n)) he
  rw [← map_mul, ← map_mul, mul_assoc, ← mul_pow,
    MvPowerSeries.mul_inv_cancel _ hc, one_pow, mul_one, Finset.sum_mul,
    Taylor.cut_eq_cut_iff] at hh
  intro i
  specialize hh i.val i.property
  simp only [map_sum, smul_mul_assoc, map_smul, smul_eq_mul, coeff_monomial,
    Taylor.idx.val_inj] at hh
  rw [← hh]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm ..

section

omit [NNData]

private def Clean (S : Set Nat.Primes) (s : Slack) : Prop :=
  ∀ p ∉ S, ∀ v : Pad p, s (.fin v) = 1

private lemma clean_pow {s : Slack} (hs : Clean S s) {x : ℂ} (hx : x ∈ F)
    (n : ℕ) (h : ∀ w : World, w.v x ≤ s w ^ n) :
    Short F S (s.bound * n) x := by
  refine ⟨hx, fun v hp ↦ ?_, fun w ↦ ?_⟩
  · simpa only [hs _ hp v, one_pow] using h (.fin v)
  · rw [mul_comm, Real.exp_nat_mul]
    apply (h w).trans
    exact pow_le_pow_left₀ (s.nonneg w)
      ((s.le_bound w).trans (by linarith [Real.add_one_le_exp s.bound])) _

private lemma clean_short {s : Slack} (hs : Clean S s) {x : ℂ} (hx : x ∈ F)
    (h : ∀ w : World, w.v x ≤ s w) :
    Short F S s.bound x := by
  simpa using clean_pow hs hx 1 (by simpa using h)

end

private lemma make_basis [SmoothKit] [PathKit] [NumberField F]
    (hp : X.param.Defined F)
    (ha : (X.param.arc 0).Adm F)
    {s t : Slack} (hs : Clean S s) (ht : Clean S t)
    (hg : ∀ (w : World) i, w.Gauss (fun _ ↦ (s w)⁻¹) ((X.param.arc 0).coord i) (s w))
    (hm : ∀ (w : World) i j, w.v (X.param.mat i j) ≤ t w) :
    ∃ C, (letters X F S).Basis C := by
  let cost := s.bound + t.bound + Fintype.card X.ι
  have hs0 := s.bound_pos
  have ht0 := t.bound_pos
  have hc : 0 ≤ cost := by unfold cost; positivity
  refine ⟨cost, ⟨hc,?_⟩, ?_, ?_⟩
  · intro n W d
    let f := ∏ i, (X.param.arc 0).coord (W i)
    change Short F S _ (coeff d f)
    have hadm : Adm F f := Adm.prod fun i _ ↦ ha.coord (W i)
    have hcf (w : World) : w.v (coeff d f) ≤ s w ^ (n + d.degree) := by
      have hprod : w.Gauss (fun _ ↦ (s w)⁻¹) f (s w ^ n) := by
        simpa [f] using w.gauss_prod Finset.univ (fun i _ ↦ hg w (W i))
      have h := hprod.coeff_uniform (inv_pos.mpr (s.pos w)) d
      rwa [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (s.pos w) _), ← pow_add] at h
    refine (clean_pow hs (hadm.mem d) _ hcf).mono ?_
    unfold cost
    rw [Nat.cast_add]
    linarith only [show 0 ≤ t.bound * (n + d.degree : ℝ) +
      (Fintype.card X.ι : ℝ) * d.degree from by positivity]
  · let b := X.lead (X.param.arc 0).base
    have h : ∀ i, Short F S cost (if i = b then 1 else 0) := by
      intro i
      split
      · exact Short.one.mono hc
      · exact Short.zero
    have he : (X.param.arc 0).coord b = 1 := (X.param.arc 0).norm
    have ho := Alphabet.Spells.linear (A := letters X F S) h
    simpa [letters, apply_ite C, he] using ho
  · intro i
    have hz : X.den = X.lead (X.param.arc 0).base := by simp [AV.den]
    rw [← X.param.evalInf_arc_zero, AV.Params.evalInf, hz]
    simp only [PV.Inf.aff_lead]
    apply Alphabet.Spells.linear
    intro j
    exact (clean_short ht (hp i j) (fun w ↦ hm w i j)).mono (by unfold cost; linarith)

public instance wordKit [SmoothKit] [PathKit] [NNTheory] [MetricKit] : WordKit where
  origin X _ _ _ F _ hF := by
    have hp := X.param_defined hF
    have ha := X.param.adm_arc hF hp hF.rat_zero X.param.reg_zero
    obtain ⟨s,hs⟩ := Adm.uniform ha.coord
    obtain ⟨t,ht⟩ := Slack.exists_majorant_v_finite
      (fun ij : Fin X.g × X.ι ↦ hp.mono (le_alg F) ij.1 ij.2)
    obtain ⟨S,hS,hs',ht',hb',hg⟩ :
        ∃ S : Set Nat.Primes, S.Finite ∧ Clean S s ∧ Clean S t ∧ Clean S (baseSlack X) ∧
          ∀ p ∉ S, X.GoodJet p := by
      have h := s.cofinite.and (t.cofinite.and ((baseSlack X).cofinite.and X.eventually_goodJet))
      have extract {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) :
          ∃ S : Set Nat.Primes, S.Finite ∧ ∀ {p}, p ∉ S → P p :=
        ⟨{p | ¬ P p}, h, fun hp ↦ not_not.mp hp⟩
      obtain ⟨S,hS,h⟩ := extract h
      exact ⟨S,hS,fun p hp ↦ (h hp).1,fun p hp ↦ (h hp).2.1,
        fun p hp ↦ (h hp).2.2.1,fun p hp ↦ (h hp).2.2.2⟩
    obtain ⟨z,hz⟩ := last_weight X
    obtain ⟨_,h⟩ := make_basis hp ha hs' ht' hs (fun w i j ↦ ht w (i,j))
    obtain ⟨_,hl⟩ := axis hF hz hS hg h
    obtain ⟨c,hc,hdense⟩ := hl.dense (baseSlack X).bound_pos.le
    refine ⟨S,hS,c,hc,fun K b hK hb m T hT ↦ ?_⟩
    have hf : (letters X K S).Spells 1 (baseSlack X).bound (denominator X b) :=
      Alphabet.Spells.linear (fun i ↦ clean_short hb' (hb.mem i) (fun w ↦ hb.bound_base w i))
    filter_upwards [hdense K (denominator X b) hK hf m T hT] with n hn N hN
    apply to_ri hb
    rw [hz]
    exact hn N hN

end

end SAV.MX
