module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Attainment
public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Recurrence
public import OAI.NumberTheory.Langlands.TraceAPI
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.PeakThin
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.SparseBasic

/-!
# Find a sharp embedding
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open _root_.Filter _root_.NumberField Real Topology FRep
open Frequency Frequency.Recurrence

variable {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal ℚ)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

lemma load_prime (h : Extremal X ι E β) (v : FinPlace ℚ) :
    ∃ x : E, IsIntegral ℤ x ∧ (X.BigGood v → X.aFrobTrace v = ι x) ∧
      ∀ σ : E →+* ℂ, ‖σ x‖ ≤ X.dim * (v.q : ℝ) ^ β := by
  have := h.finite
  by_cases g : X.BigGood v
  · obtain ⟨t,ht,he⟩ := descent_aFrobTrace_of_roots (h.toRecognized.roots g)
    let j := ι.comp E.val.toRingHom
    refine ⟨⟨t,ht⟩, (isIntegral_algHom_iff j.toIntAlgHom j.injective).mp ?_, fun _ => he,
      allNormLe_iff.mp ((allNormLe_map_iff j).mp ?_)⟩
    · exact he ▸ integral_aFrobTrace_of_roots (h.integral v g)
    · exact he ▸ bound_aFrobTrace_of_roots (h.bound v g)
  · refine ⟨0, isIntegral_zero, fun e => (g e).elim, fun σ => ?_⟩
    simp
    positivity

public lemma unram_char {v} (g : X.BigGood v) : Unram X.char v := by
  intro i hi a
  rw [char, map_mul, show X.ρ (v.loc.galMap i) = 1 from g.unramifiedAt i hi, mul_one]
  rfl

lemma raised (C β b : ℝ) (lt : β < b) :
    ∀ᶠ v : FinPlace ℚ in cofinite, C * (v.q : ℝ) ^ β ≤ (v.q : ℝ) ^ b := by
  filter_upwards [(((tendsto_rpow_atTop (sub_pos.mpr lt)).comp
    tendsto_natCast_atTop_atTop).comp FinPlace.tendsto_q_cofinite).eventually (eventually_ge_atTop C)]
    with v hv
  have hq := v.q_pos
  have pos : 0 < (v.q : ℝ) := by exact_mod_cast hq
  rw [← le_div_iff₀ (by positivity), ← Real.rpow_sub pos]
  exact hv

public theorem loud [RecognitionTheorem] (h : Extremal X ι E β) (hb : 0 < β) :
    ∃ (σ : E →+* ℂ) (a : FinPlace ℚ → ℂ), Input X.char (ι.comp E.val.toRingHom) σ a (2*β) := by
  have := h.finite
  have : NumberField E := ⟨⟩
  choose x int eq bd using load_prime h
  have good := h.toTraceOK.eventually_bigGood

  let w (σ : E →+* ℂ) v := ‖σ (x v)‖ ^ 2
  have square (v : FinPlace ℚ) (a : ℝ) :
      (v.q : ℝ) ^ (2*a) = ((v.q : ℝ) ^ a)^2 := by
    rw [two_mul, Real.rpow_add (by exact_mod_cast v.q_pos), sq]

  obtain ⟨σ, hl⟩ : ∃ σ, ∀ b < 2*β, ∃ᶠ T in atTop,
      exp (b*T) < (PNT.ideals ℚ).mass (w σ) (Set.Icc T (T+1)) := by
    by_contra! fail
    have any : ∀ᶠ a in 𝓝[<] β, ∀ σ,
        SampleSet {v | w σ v ≤ (v.q : ℝ) ^ (2*a)} Nat.cast := by
      apply eventually_all.mpr
      intro σ
      obtain ⟨b, bsave, low⟩ := fail σ
      filter_upwards [Ioo_mem_nhdsLT
        (max_lt hb (by linarith : b/2 < β))] with a ha
      obtain ⟨pos, lt⟩ := max_lt_iff.mp ha.1
      exact thin (by positivity) (by linarith : b < 2*a) (fun _ => sq_nonneg _) low
    obtain ⟨a, ha, all⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hb)).and any).exists
    have s := (sample_all (fun σ v => w σ v ≤ (v.q : ℝ) ^ (2*a)) all).inter_cofinite
      (T := {v | X.BigGood v}) good
    refine ha.2.not_ge (h.least (RecognitionTheorem.sparse h.toTraceOK
      ⟨h.finite, ha.1.le, _, _, s, Nat.mono_cast, natCast_sample_gap, fun _ => 1,
        isLittleO_log_const 1, 1, zero_le_one, fun v hv => ?_⟩))
    refine ⟨Nat.zero_lt_one, _, (x v).property, eq v hv.2, ?_, ?_⟩
    · rw [Nat.cast_one, one_mul]
      exact (isIntegral_algHom_iff E.val.toRingHom.toIntAlgHom E.val.injective).mpr (int v)
    · rw [one_mul]
      refine (allNormLe_map_iff E.val.toRingHom).mpr (allNormLe_iff.mpr fun σ => ?_)
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← square]
      exact hv.1 σ

  refine ⟨σ, fun v => σ (x v), h.isContinuous.continuous_char,
    ?_, good.mono (fun _ => unram_char), ?_, ?_, hl⟩
  · intro g a
    rw [char, char, map_mul, map_mul X.ρ, LinearMap.trace_mul_comm]
  · refine ⟨1, Nat.zero_lt_one, β+1, by linarith, ?_⟩
    filter_upwards [good, raised X.dim β (β+1) (by linarith)] with v hv hh
    refine ⟨x v, ?_, eq v hv, rfl, fun τ => ?_⟩
    · rw [Nat.cast_one, one_mul]
      convert int v using 1
    have base : (1 : ℝ) ≤ v.q := by exact_mod_cast v.one_lt_q.le
    refine le_trans (log_le_log (by positivity)
      (max_le (one_le_rpow base (by positivity)) ((bd v τ).trans hh))) ?_
    rw [log_rpow (by positivity)]
    linarith
  · intro b hb
    filter_upwards [raised ((X.dim : ℝ)^2) _ _ hb] with v hv
    rw [square, ← mul_pow] at hv
    exact (pow_le_pow_left₀ (norm_nonneg _) (bd v σ) _).trans hv

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
