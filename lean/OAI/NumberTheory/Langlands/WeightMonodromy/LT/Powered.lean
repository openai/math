module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Detector
public import OAI.ArithmeticGeometry.Langlands.WeilHeightFacts.WeilHeightAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.PoweredAPI
import OAI.ArithmeticGeometry.Langlands.Packing
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Seasons
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Relations.Spectral
import OAI.ArithmeticGeometry.Langlands.Minpoly
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Applying a detector at unramified places
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands Langlands

open _root_.Filter Real _root_.NumberField

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

theorem Detector.bounds [WeilHeightFacts] (det : Detector)
    {c : Codec E K} {R : Rows (AbsGal F) K} {v}
    (reg : RegularTest R v) (early : Startup c (scan R))
    {δ : ℝ} (hδ : 0 ≤ δ) (gap : δ * Fintype.card R.ι < 1)
    {S} (late : Returns c (scan R) δ S)
    {L : Type} [Field L] [CharZero L] (j : K →+* L) {x : L}
    (hx : ((minpoly K (R.act v.aFrob)).map j).IsRoot x) :
    IsIntegral ℤ x ∧ ∀ s ∈ S, AllNormLe x ((v.q : ℝ) ^ s) := by
  have q1 : (1:ℝ) < v.q := by exact_mod_cast v.one_lt_q
  obtain ⟨C, r⟩ := det c R v reg δ hδ gap
  have pat := r.double early late (log_pos q1) (minpoly.monic (LinearMap.isIntegral _))
    (fun _ _ => norm_coeff_rem_minpoly_le_one _ (fun _ => (R.norm_act ..).le) _ _)
  obtain ⟨hi, ha⟩ := (pat.relations j hx).spectral
  refine ⟨hi, fun s hs => ?_⟩
  rw [rpow_def_of_pos (by positivity), mul_comm]
  exact ha _ ⟨_, hs, rfl⟩

/-- A convenience for supplying budgets from denominator and house bounds. -/
theorem cheap_emb (c : Codec E K) {z : E} {m : ℕ} (mp : 0 < m)
    (hi : IsIntegral ℤ (m * z)) {d e a : ℝ}
    (hz : house z ≤ exp a) (hd : log m ≤ d) (he : log m + a ≤ e) :
    Cheap c (c.emb z) d e := by
  have mp' : 0 < (m:ℝ) := by positivity
  refine ⟨m, ⟨_, hi⟩, mp, (log_le_iff_le_exp mp').mp hd, ?_, ?_⟩
  · change house (m * z) ≤ _
    rw [house_nat_mul]
    replace he := exp_le_exp.mpr he
    rw [exp_add, exp_log mp'] at he
    exact (mul_le_mul_of_nonneg_left hz mp'.le).trans he
  · change _ = c.emb (m * z)
    rw [map_mul, map_natCast]

section
variable {c : Codec E K} {R : Rows (AbsGal ℚ) K} {β : ℝ}
    (s : Trace.PowerSample c.emb R β)

private lemma rate : RateSeason c (scan R) s.S β := by
  intro ε hε
  filter_upwards [tendsto_log_q_degreeOne.eventually
      (eventually_ge_atTop (log s.C / (ε/2))),
    (eventually_inf_principal.mp (s.little.bound (half_pos hε))).degreeOne]
    with v high little hv
  have q1 : (1:ℝ) < v.q := by exact_mod_cast v.one_lt_q
  have qp := log_pos q1
  have small : log (s.m v) ≤ ε/2 * log v.q := by
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs, abs_of_pos qp] using little hv
  have hz : house (s.t v) ≤ exp (log s.C + log v.q * β) := by
    rw [exp_add, exp_log s.C_pos, ← rpow_def_of_pos (by positivity), house]
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg s.C_pos.le (by positivity))).mpr (fun i => allNormLe_iff.mp (s.norm v hv) i)
  rw [scan, s.coeff v hv]
  refine cheap_emb c (s.m_pos _ hv) (s.integral _ hv) hz ?_ ?_
  · exact small.trans (by gcongr;linarith)
  · linarith [(div_le_iff₀ (half_pos hε)).mp high]

include s in
private lemma start : Startup c (scan R) := by
  refine .sample s.sample ?_ (rate s).poly
  filter_upwards [s.gap.bound zero_lt_one] with j hj
  exact (le_abs_self _).trans (by simpa using hj)

end

theorem Detector.powered [WeilHeightFacts] (det : Detector) : Trace.Powered := by
  constructor
  intro E K _ _ _ _ _ i hi R hr β hβ s v hv L _ _ j x hx
  obtain ⟨c, rfl⟩ := Codec.exists_codec i hi
  have reg : RegularTest R v :=
    ⟨hr, fun w he => FinPlace.p_injective he ▸ ⟨by simp, hv⟩⟩
  have pos : 0 < 1/(Fintype.card R.ι+1 : ℝ) := by positivity
  have h := det.bounds reg (start s) pos.le (by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith)
    ((rate s).returns hβ s.sample pos) j hx
  exact ⟨h.1, h.2 _ rfl⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
