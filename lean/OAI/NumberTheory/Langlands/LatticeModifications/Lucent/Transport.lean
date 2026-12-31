module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Domain
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Convolution
import OAI.NumberTheory.Langlands.LatticeModifications.SimplexVolume

/-!
Two transport consequences of local price translations.

* Uniform aperture masses at all heights force the uniform simplex law.
* Weighted propagation of lower bounds for densities.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open MeasureTheory
open scoped ENNReal

variable {ι : Type*} [Fintype ι]

/-- Translations for prices in a simplex. -/
def Moves (z : (ι → ℝ)) (w : ℝ) (μ ν : Measure (ι → ℝ)) :=
  ∀ l ∈ simplex z w, ∀ S : Set (ι → ℝ), MeasurableSet S → μ S ≤ ν {x | x - l ∈ S}

variable {z y : (ι → ℝ)} {w b h c : ℝ} {μ ν : Measure (ι → ℝ)}

lemma Moves.mass [IsFiniteMeasure ν] (m : Moves z w μ ν)
    (hz : ∀ i, 0 < z i) {S} (hS : MeasurableSet S) :
    ENNReal.ofReal (simplexVol z w) * μ S ≤ ν univ * volume S := by
  rw [← volume_simplex hz]
  let f := (simplex z w).indicator (fun _ => (1:ℝ≥0∞))
  have hm := measurableSet_simplex z w
  have g := slide_mass ν f (fun _ => 1) (μ S) S (measurable_const.indicator hm)
    measurable_const hS
    (fun _ _ _ => indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one))
    (fun l hl => m l (of_not_not fun h => hl (indicator_of_notMem h _)) S hS)
  simpa [f, lintegral_indicator hm] using g

/-- Exact masses force the entire measure. -/
lemma uniform_of_moves [IsFiniteMeasure μ]
    (hz : ∀ i, 0 < z i) (hb : 0 < b) (hc : 0 ≤ c)
    (mass : μ.real univ = c * simplexVol z b)
    (supp : ∀ᵐ x ∂μ, x ∈ domain z b)
    (step : ∀ B > b, ∃ ν : Measure (ι → ℝ), IsFiniteMeasure ν ∧
      ν.real univ = c * simplexVol z B ∧ Moves z (B-b) μ ν) :
    μ = ENNReal.ofReal c • volume.restrict (simplex z b) := by
  rw [Measure.restrict_congr_set (simplex_domain_ae hz hb)]
  apply Measure.eq_of_le_of_measure_univ_eq
  swap
  · rw [Measure.smul_apply, Measure.restrict_apply_univ, domain_volume hz hb, smul_eq_mul,
      ← ENNReal.ofReal_mul hc, ← mass, ofReal_measureReal (measure_ne_top _ _)]
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.smul_apply, Measure.restrict_apply hS, smul_eq_mul,
    ← measure_inter_conull (t := domain z b) (μ := μ) supp]
  set T := S ∩ domain z b
  have uf (r : ℝ) (hr : r ∈ Ioo 0 1) :
      ENNReal.ofReal (r ^ Fintype.card ι) * μ T ≤ ENNReal.ofReal c * volume T := by
    let B := b / (1-r)
    have hr' : 0 < 1-r := sub_pos.mpr hr.2
    have hB : 0 < B := div_pos hb hr'
    have eqn : B-b = r * B := by linarith [show (1-r)*B = b from mul_div_cancel₀ _ hr'.ne']
    obtain ⟨ν,_,gt,m⟩ := step B (sub_pos.mp (eqn.symm ▸ (mul_pos hr.1 hB)))
    have mv := m.mass hz (hS.inter (domain_mble z b))
    have e : simplexVol z (B-b) = r ^ Fintype.card ι * simplexVol z B := by
      rw [eqn]
      simpa only [one_smul, div_one] using vol_scale z B one_pos hr.1
    rw [e, mul_comm _ (simplexVol _ _), ENNReal.ofReal_mul (simplexVol_pos hz hB).le,
      ← ofReal_measureReal (measure_ne_top ν _), gt, ENNReal.ofReal_mul hc, mul_comm (ENNReal.ofReal c),
      mul_assoc, mul_assoc] at mv
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (simplexVol_pos hz hB)).ne'
      ENNReal.ofReal_ne_top).mp mv
  have t : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ Fintype.card ι) * μ T) (𝓝[<] 1) (𝓝 (μ T)) := by
    have tr : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tr.pow (Fintype.card ι)))
      (Or.inr (measure_ne_top μ T))
  exact le_of_tendsto t (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) (fun r => uf r))

def Foot (μ : Measure (ι → ℝ)) (y : ι → ℝ) (P : ℝ → ℝ) :=
  ∀ t, (∫⁻ x, ENNReal.ofReal (t-y ⬝ᵥ x) ∂μ) ≤ ENNReal.ofReal (P t)

variable {P : ℝ → ℝ}

lemma uniform_foot (hy : ∀ i, 0 < y i) (hP : ∀ t, 0 ≤ P t) (hc : 0 ≤ c)
    (f : ∀ b > 0, Foot (ENNReal.ofReal c • volume.restrict (simplex z b)) y P) (t : ℝ) :
    c * simplexCall y t ≤ P t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [call_free y ht, mul_zero]
    exact hP _
  obtain ⟨M,hM⟩ := domain_bound hy t z
  obtain ⟨b,hb⟩ := exists_gt (max M 0)
  have g := f b (max_lt_iff.mp hb).2 t
  rw [lintegral_smul_measure, smul_eq_mul] at g
  apply (ENNReal.ofReal_le_ofReal_iff (hP _)).mp
  rw [ENNReal.ofReal_mul hc, ← call_lintegral hy ht]
  apply le_trans _ g
  apply mul_le_mul_right
  apply lintegral_mono_set
  exact fun x hx =>
    ⟨hx.1, (hM x (simplex_sub_domain _ _ hx)).trans_lt (max_lt_iff.mp hb).1⟩

private lemma Moves.bound [IsFiniteMeasure ν] (m : Moves z w μ ν) (f : Foot ν y P)
    (hy : ∀ i, 0 < y i) {t M : ℝ} (t0 : 0 < t)
    (wt : simplex y t ⊆ simplex z w)
    {S} (hS : MeasurableSet S) (hM : ∀ x ∈ S, y ⬝ᵥ x ≤ M) :
    ENNReal.ofReal (simplexCall y t) * μ S ≤ ENNReal.ofReal (P (t+M)) * volume S := by
  apply le_trans _ (mul_le_mul_left (f (t+M)) _)
  rw [← call_lintegral hy t0, ← lintegral_indicator (measurableSet_simplex y t)]
  apply slide_mass
  · exact (measurable_const.sub (dot_cont y).measurable).ennreal_ofReal.indicator
      (measurableSet_simplex ..)
  · exact (measurable_const.sub (dot_cont y).measurable).ennreal_ofReal
  · exact hS
  · intro x l hx
    have h := hM _ hx
    rw [dotProduct_sub] at h
    exact indicator_apply_le' (fun _ => ENNReal.ofReal_le_ofReal (by linarith)) (fun _ => zero_le)
  · intro l hl
    exact m l (wt (of_not_not fun h => hl (indicator_of_notMem h _))) S hS

lemma eventually_lt_pressure [IsFiniteMeasure μ]
    (hz : ∀ i, 0 < z i) (hb : 0 < b) (supp : ∀ᵐ x ∂μ, x ∈ domain z b)
    (hy : ∀ i, 0 < y i) (hP : ∀ t, 0 ≤ P t)
    (cof : ∀ w, ∃ ν, IsFiniteMeasure ν ∧ Moves z w μ ν ∧ Foot ν y P)
    {r : ℝ} (hr : r < μ.real univ / simplexVol z b) :
    ∀ᶠ t in atTop, r < P t / simplexCall y t := by
  obtain ⟨M,hM⟩ := domain_bound hz b y
  let e := μ.real univ / simplexVol z b
  have he := (call_shift hy (-M)).mul_const e
  rw [one_mul] at he
  filter_upwards [eventually_gt_atTop M, eventually_gt_atTop (0:ℝ), he.eventually_const_lt hr]
    with t tM ht rt
  have tu : 0 < t + -M := sub_pos.mpr tM
  obtain ⟨W,hW⟩ := domain_bound hy (t + -M) z
  obtain ⟨ν,_,m,f⟩ := cof (W+1)
  have g := m.bound f hy tu (fun _ hx => ⟨hx.1,
    (hW _ (simplex_sub_domain _ _ hx)).trans_lt (lt_add_one _)⟩) (domain_mble ..) hM
  apply lt_of_lt_of_le rt
  dsimp only [e]
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (call_pos hy ht),
    ← mul_div_assoc, div_le_iff₀ (simplexVol_pos hz hb)]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hP _) (simplexVol_pos hz hb).le)).mp
  rw [ENNReal.ofReal_mul (call_pos hy tu).le, ENNReal.ofReal_mul (hP _),
    ofReal_measureReal (measure_ne_top _ _)]
  rw [← measure_inter_conull (t := domain z b) (μ := μ) supp, univ_inter]
  rwa [neg_add_cancel_right, domain_volume hz hb] at g

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
