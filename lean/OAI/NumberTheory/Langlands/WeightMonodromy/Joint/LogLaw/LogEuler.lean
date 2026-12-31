module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Partial
import OAI.NumberTheory.Langlands.LFuncPrimes
import OAI.NumberTheory.Langlands.RootsBase
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# First-order term of log-Euler products
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint


open Filter Asymptotics Frequency
open scoped Topology

variable {F : Type} [Field F] [NumberField F]

def LogLaw (w : FinPlace F → ℝ) (d : ℝ) : Prop :=
  (∀ σ : ℝ, 1 < σ → Summable (fun v => w v / (v.q : ℝ) ^ σ)) ∧
    (fun σ => (∑' v, w v / (v.q : ℝ) ^ σ) -
      d * Real.log (1/(σ-1))) =O[𝓝[>] 1] (fun _ => (1 : ℝ))

namespace LogLaw

variable {w u : FinPlace F → ℝ} {d e : ℝ}

lemma add (h : LogLaw w d) (k : LogLaw u e) : LogLaw (fun v => w v + u v) (d+e) := by
  simp only [LogLaw, add_div]
  refine ⟨fun σ hσ => (h.1 σ hσ).add (k.1 σ hσ), (h.2.add k.2).congr' ?_ .rfl⟩
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [(h.1 σ hσ).tsum_add (k.1 σ hσ)]
  ring

lemma smul (h : LogLaw w d) (c : ℝ) : LogLaw (fun v => c * w v) (c*d) := by
  simp only [LogLaw, mul_div_assoc]
  refine ⟨fun σ hσ => (h.1 σ hσ).mul_left _, ?_⟩
  simpa only [tsum_mul_left, mul_assoc, mul_sub] using h.2.const_mul_left c

private lemma boundedSum {r : ℝ → FinPlace F → ℝ} {M : FinPlace F → ℝ}
    (hM : Summable M) (h : ∀ σ : ℝ, 1 < σ → ∀ v, ‖r σ v‖ ≤ M v) :
    (∀ σ : ℝ, 1 < σ → Summable (r σ)) ∧
    (fun σ => ∑' v, r σ v) =O[𝓝[>] 1] (fun _ => (1 : ℝ)) := by
  refine ⟨fun σ hσ => hM.of_norm_bounded (h σ hσ), isBigO_iff.mpr ⟨∑' v, M v, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [norm_one, mul_one]
  exact tsum_of_norm_bounded hM.hasSum (h σ hσ)

lemma finite (h : ∀ᶠ v in cofinite, w v = 0) : LogLaw w 0 := by
  have hw : Summable w := summable_of_hasFiniteSupport h
  simp only [LogLaw, zero_mul, sub_zero]
  refine boundedSum hw.norm (fun σ hσ v => ?_)
  rw [norm_div]
  exact div_le_self (norm_nonneg _) ((Real.one_le_rpow
    (by exact_mod_cast v.one_lt_q.le) (by linarith)).trans (Real.le_norm_self _))

lemma congr (hw : LogLaw w d) (h : w =ᶠ[cofinite] u) : LogLaw u d := by
  have : LogLaw (fun v => u v - w v) 0 := finite (h.mono fun _ hv => sub_eq_zero.mpr hv.symm)
  simpa using this.add hw

lemma sum {I : Type} {s : Finset I} {w : I → FinPlace F → ℝ} {d : I → ℝ}
    (h : ∀ i ∈ s, LogLaw (w i) (d i)) :
    LogLaw (fun v => ∑ i ∈ s, w i v) (∑ i ∈ s, d i) := by
  induction s using Finset.cons_induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact finite (Eventually.of_forall fun _ => rfl)
  | cons i s _ ih =>
    simp only [Finset.sum_cons]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

private lemma linear {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖z.re - Real.log ‖(1 - z)⁻¹‖‖ ≤ ‖z‖ ^ 2 := by
  rw [norm_sub_rev, ← Complex.log_re, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ((Complex.norm_log_one_sub_inv_sub_self_le
    (by linarith)).trans ?_)
  rw [mul_div_assoc]
  apply mul_le_of_le_one_right (sq_nonneg _)
  rw [div_le_iff₀ (by norm_num), inv_eq_one_div, div_le_iff₀ (by linarith)]
  linarith

private lemma multiset {A : Type} (a : A → ℂ) (c : ℂ) {t : ℝ}
    {s : Multiset A} (ht : t ≤ 1/2) (h : ∀ x ∈ s, ‖a x * c‖ ≤ t) :
    let p := (s.map fun x => 1 - a x * c).prod⁻¹
    p ≠ 0 ∧
    ‖((s.map a).sum * c).re - Real.log ‖p‖‖ ≤ s.card * t ^ 2 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    obtain ⟨hp, he⟩ := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    have h0 : (1 - a x * c)⁻¹ ≠ 0 :=
      inv_ne_zero (sub_ne_zero.mpr fun e => by rw [← e, norm_one] at hx; linarith)
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_inv, Multiset.sum_cons,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨mul_ne_zero h0 hp, ?_⟩
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h0) (norm_ne_zero_iff.mpr hp),
      add_mul, Complex.add_re, add_sub_add_comm, add_mul, one_mul, add_comm _ (t^2)]
    exact (norm_add_le ..).trans (add_le_add ((linear (hx.trans ht)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hx _)) he)

private lemma log_hasSum {I : Type} {f : I → ℂ} {z : ℂ} (h : HasProd f z)
    (hf : ∀ i, f i ≠ 0) (hz : z ≠ 0) :
    HasSum (fun i => Real.log ‖f i‖) (Real.log ‖z‖) := by
  unfold HasProd at h
  refine (h.norm.log (norm_ne_zero_iff.mpr hz)).congr (fun s => ?_)
  rw [norm_prod, Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (hf i))]

variable {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)}
    {ι : QpBar p ≃+* ℂ} {b : ℤ} {S : Finset (FinPlace F)}
    (purity : ∀ v ∉ S, ∀ z ∈ X.aFrobRoots v, ‖ι z‖ = (v.q : ℝ) ^ ((b : ℝ) / 2))

include purity

private lemma local_error (σ : ℝ) (hσ : 1 < σ) (v : FinPlace F) :
    let P := partialFactor X ι S (σ + b/2) v
    P ≠ 0 ∧ ‖(partialTrace X ι b S v).re / (v.q : ℝ) ^ σ - Real.log ‖P‖‖ ≤
      X.dim * (v.q : ℝ) ^ (-2 : ℝ) := by
  dsimp only
  unfold partialFactor partialTrace
  split
  · simp only [norm_one, Complex.zero_re, zero_div, Real.log_one, sub_self, norm_zero]
    exact ⟨one_ne_zero, by positivity⟩
  rename_i hv
  have hq : 2 ≤ (v.q : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt v.one_lt_q)
  let r := -(b : ℝ) / 2 - σ
  have hpos : 0 < (v.q : ℝ) := by linarith
  let c : ℂ := Complex.ofReal ((v.q : ℝ) ^ r)
  rw [show (v.q : ℂ) ^ (-(↑σ + ↑b/2 : ℂ)) = c from by
        unfold c r; rw [Complex.ofReal_cpow hpos.le]; push_cast; congr 1; ring]
  have ht : (v.q : ℝ) ^ (-1 : ℝ) ≤ 1/2 := by
    rw [Real.rpow_neg_one, one_div]; gcongr
  have hz (z) (hz : z ∈ X.aFrobRoots v) :
      ‖ι z * c‖ ≤ (v.q : ℝ) ^ (-1 : ℝ) := by
    rw [norm_mul, purity v hv _ hz, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_add hpos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [r]; linarith)
  obtain ⟨hn, he⟩ := multiset ι c ht hz
  refine ⟨hn, ?_⟩
  rw [← map_multiset_sum, show (X.aFrobRoots v).sum = X.aFrobTrace v from X.sum_roots _,
      show (X.aFrobRoots v).card = X.dim from X.card_roots _,
      sq, ← Real.rpow_add hpos, show (-1 : ℝ) + -1 = -2 by norm_num] at he
  have e (z : ℂ) : (z * c).re =
      (((v.q : ℝ) ^ (-(b : ℝ)/2)) • z).re / (v.q : ℝ) ^ σ := by
    simp only [c, r, Real.rpow_sub hpos, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.real_smul]
    ring
  rwa [← e]

theorem of_halfPlane (h : HalfPlane X ι b S) :
    LogLaw (fun v => (partialTrace X ι b S v).re) (X.tateMult b) := by
  let T (σ : ℝ) v := (partialTrace X ι b S v).re / (v.q : ℝ) ^ σ
  let R (σ : ℝ) v := T σ v - Real.log ‖partialFactor X ι S (σ + b/2) v‖
  obtain ⟨summable, bound⟩ := boundedSum (r := R)
    ((FinPlace.summable_q_rpow F (a := -2) (by norm_num)).mul_left (X.dim : ℝ))
    (fun σ hσ v => (local_error purity σ hσ v).2)
  obtain ⟨G, hg, prod⟩ := h
  have sum (σ : ℝ) (hσ : 1 < σ) : HasSum (T σ)
      ((∑' v, R σ v) + (Real.log ‖G σ‖ + X.tateMult b * Real.log (1/(σ-1)))) := by
    have hz : G σ ≠ 0 := (hg σ (by rw [Complex.ofReal_re]; linarith)).2
    have hn : ‖(σ : ℂ) - 1‖ = σ - 1 := by
      simpa using (Complex.norm_of_nonneg (sub_nonneg.mpr hσ.le))
    have hn' : ‖(σ : ℂ) - 1‖ ≠ 0 := by rw [hn]; linarith
    have hp := log_hasSum (prod σ hσ).2 (fun v => (local_error purity σ hσ v).1)
      (div_ne_zero hz (pow_ne_zero _ (norm_ne_zero_iff.mp hn')))
    rw [norm_div, norm_pow, Real.log_div (norm_ne_zero_iff.mpr hz) (pow_ne_zero _ hn'),
      Real.log_pow, hn] at hp
    simpa [R, sub_eq_add_neg] using ((summable σ hσ).hasSum.add hp)
  refine ⟨fun σ hσ => (sum σ hσ).summable, ?_⟩
  have h1 := hg (↑(1 : ℝ)) (by norm_num)
  have hc : ContinuousAt (fun σ : ℝ => Real.log ‖G σ‖) 1 :=
    (h1.1.continuousAt.comp Complex.continuous_ofReal.continuousAt).norm.log
      (norm_ne_zero_iff.mpr h1.2)
  refine (bound.add ((hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ)).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  change _ = (∑' v, T σ v) - _
  rw [(sum σ hσ).tsum_eq]
  ring

end LogLaw

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
