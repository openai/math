module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open MeasureTheory Filter Set Topology
open scoped ENNReal

def liquid (f : ℝ → ℝ) := 2 * ∫⁻ t in Ioi 0, ENNReal.ofReal (f t)

def tranche (f : ℝ → ℝ) (p : ℝ) := 2 * ∫ t in Ioc 0 p, f t

structure Flow (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  nn t : 0 ≤ f t
  anti : Antitone f

namespace Flow

variable {f g : ℝ → ℝ} (hf : Flow f)

include hf

lemma add (hg : Flow g) : Flow (fun t => f t + g t) :=
  ⟨hf.cont.add hg.cont,fun t => add_nonneg (hf.nn t) (hg.nn t),hf.anti.add hg.anti⟩

lemma mul {c : ℝ} (hc : 0 ≤ c) : Flow (fun t => c * f t) :=
  ⟨continuous_const.mul hf.cont,fun t => mul_nonneg hc (hf.nn t),
    fun _ _ h => mul_le_mul_of_nonneg_left (hf.anti h) hc⟩

lemma liquid_add (hg : Flow g) : liquid (fun t => f t + g t) = liquid f + liquid g := by
  rw [liquid,liquid,liquid,← mul_add,
    ← lintegral_add_left hf.cont.measurable.ennreal_ofReal]
  congr 1
  exact lintegral_congr fun t => ENNReal.ofReal_add (hf.nn _) (hg.nn _)

lemma tranche_nn p : 0 ≤ tranche f p :=
  mul_nonneg (by norm_num) (integral_nonneg hf.nn)

lemma ofReal_tranche (p : ℝ) :
    ENNReal.ofReal (tranche f p) =
      2 * ∫⁻ t in Ioc 0 p, ENNReal.ofReal (f t) := by
  rw [tranche, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal hf.cont.integrableOn_Ioc (.of_forall hf.nn)]

lemma ceiling {C : ℝ} (hc : 0 ≤ C) :
    liquid f ≤ ENNReal.ofReal C ↔ ∀ p : ℝ, 0 ≤ p → tranche f p ≤ C := by
  constructor
  · intro h p _
    rw [← ENNReal.ofReal_le_ofReal_iff hc, hf.ofReal_tranche]
    exact le_trans (mul_le_mul' le_rfl (lintegral_mono' (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl)) h
  · intro h
    have cov : ⋃ n : ℕ, Ioc (0 : ℝ) n = Ioi 0 :=
      iUnion_Ioc_eq_Ioi_self_iff.2 (fun x _ ↦ exists_nat_ge x)
    have m : Monotone (fun n : ℕ => Ioc (0 : ℝ) n) :=
      fun _ _ h => Ioc_subset_Ioc le_rfl (by exact_mod_cast h)
    rw [liquid,← cov,setLIntegral_iUnion_of_directed _ m.directed_le,
      ENNReal.mul_iSup]
    exact iSup_le fun n => hf.ofReal_tranche _ ▸ ENNReal.ofReal_le_ofReal (h n (by positivity))

lemma byte {p : ℝ} (hp : 0 ≤ p) : 2 * p * f p ≤ tranche f p := by
  rw [mul_assoc,tranche]
  gcongr
  simpa [setIntegral_const,Real.volume_real_Ioc_of_le hp] using
    (setIntegral_mono_on (integrableOn_const (μ := volume) (s := Ioc 0 p) (C := f p) measure_Ioc_lt_top.ne)
      hf.cont.integrableOn_Ioc measurableSet_Ioc fun t ht => hf.anti ht.2)

lemma compare (hg : Flow g) {p} (h : ∀ t ∈ Ioc 0 p, f t ≤ g t) :
    tranche f p ≤ tranche g p :=
  mul_le_mul_of_nonneg_left (setIntegral_mono_on hf.cont.integrableOn_Ioc
    hg.cont.integrableOn_Ioc measurableSet_Ioc h) (by norm_num)

lemma tranche_add (hg : Flow g) (p : ℝ) :
    tranche (fun t => f t + g t) p = tranche f p + tranche g p := by
  unfold tranche
  rw [integral_add hf.cont.integrableOn_Ioc hg.cont.integrableOn_Ioc,mul_add]

omit hf in
lemma tranche_mul (c p : ℝ) : tranche (fun t => c * f t) p = c * tranche f p := by
  unfold tranche
  rw [integral_const_mul,mul_left_comm]

lemma tendsto {I : Type*} {l : Filter I} {F : I → ℝ → ℝ}
    (hF : ∀ i, Flow (F i))
    (h : ∀ t, Tendsto (fun i => F i t) l (𝓝 (f t)))
    {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun i => tranche (F i) p) l (𝓝 (tranche f p)) := by
  have u : TendstoLocallyUniformly F f l := by
    rw [Metric.tendstoLocallyUniformly_iff]
    intro ε he x
    obtain ⟨a,b,hx,hx',w⟩ := exists_Icc_mem_subset_of_mem_nhds
      ((hf.cont.tendsto x) (Ioo_mem_nhds
        (show f x - ε/3 < f x by linarith) (show f x < f x + ε/3 by linarith)))
    have ub : f a < f x + 2*ε/3 :=
      (w ⟨le_rfl,hx.1.trans hx.2⟩).2.trans (by linarith)
    have lb : f x - 2*ε/3 < f b :=
      lt_trans (by linarith) (w ⟨hx.1.trans hx.2,le_rfl⟩).1
    refine ⟨_,hx',?_⟩
    filter_upwards [(h a).eventually (gt_mem_nhds ub),(h b).eventually (lt_mem_nhds lb)]
      with i ha hb t ht
    rw [Real.dist_eq,abs_lt]
    have wa : f x - ε/3 < f t := (w ht).1
    have wb : f t < f x + ε/3 := (w ht).2
    constructor
    · linarith [(hF i).anti ht.1]
    · linarith [(hF i).anti ht.2]
  apply Tendsto.const_mul
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp u (Icc 0 p) isCompact_Icc)
    (ε/(p+1)) (by positivity)] with i hi
  rw [dist_comm,dist_eq_norm_sub,← integral_sub hf.cont.integrableOn_Ioc
    (hF i).cont.integrableOn_Ioc]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const (C := ε/(p+1))
    measure_Ioc_lt_top fun t ht => by rw [← dist_eq_norm_sub]; exact (hi t ⟨ht.1.le,ht.2⟩).le) ?_
  rw [Real.volume_real_Ioc_of_le hp, sub_zero, div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity)]
  linarith

end Flow
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
