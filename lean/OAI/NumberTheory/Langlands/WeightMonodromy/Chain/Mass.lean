module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Template
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Angular mass estimates
-/


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square Set
lemma density_lower {x : ℝ} (hx : |x| ≤ 1) : 1/16 ≤ density x := by
  unfold density
  apply one_div_le_one_div_of_le (by positivity)
  have : 1 + x^2 ≤ 2 := by linarith [(sq_le_one_iff_abs_le_one x).mpr hx]
  rw [show (16 : ℝ) = 4 * 2^2 by norm_num]
  gcongr
  exact Real.pi_le_four

lemma density_compare {x y δ : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hd : |y - x| ≤ δ) : density x ≤ (1 + 8 * δ) * density y := by
  have x2 := (sq_le_one_iff_abs_le_one x).mpr hx
  have y2 := (sq_le_one_iff_abs_le_one y).mpr hy
  have d0 := (abs_nonneg _).trans hd
  have d : y^2 - x^2 ≤ δ * 2 := by
    rw [sq_sub_sq, mul_comm]
    apply (le_abs_self _).trans
    rw [abs_mul]
    gcongr
    exact (abs_add_le y x).trans (by linarith)
  have d' : (1 + y^2)^2 - (1 + x^2)^2 ≤ 4 * (δ * 2) := by
    rw [sq_sub_sq, add_sub_add_left_eq_sub]
    exact mul_le_mul_of_nonneg (by linarith) d (by positivity) (by positivity)
  rw [density, density, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, mul_left_comm, mul_le_mul_iff_right₀ Real.pi_pos]
  have : 1 ≤ (1 + x^2)^2 := one_le_pow₀ (by linarith [sq_nonneg x])
  linarith only [d', mul_le_mul_of_nonneg_left this d0]

lemma area_mul_mass (s : Set Angle) : area * ω.real s = angles.real s := by
  rw [← area_smul_omega, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal area_pos.le]

namespace Template

variable {X : ℝ} {t : Template X}

lemma interval_subset {c w} (hz : t.zone c w ⊆ arc) : Icc (c-w) (c+w) ⊆ Icc (-1) 1 :=
  fun x hx => (hz (a := (t.face,x)) ⟨rfl, hx⟩).2

lemma density_bounds {c w} (hz : t.zone c w ⊆ arc) (hw : 0 ≤ w) :
    ∃ x ∈ t.zone c w, ∃ y ∈ t.zone c w,
      density x.2 * (2 * w) ≤ area * ω.real (t.zone c w) ∧
      area * ω.real (t.zone c w) ≤ density y.2 * (2 * w) := by
  let s := Icc (c-w) (c+w)
  have sne : s.Nonempty := ⟨c, by linarith, by linarith⟩
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn sne continuous_density.continuousOn
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn sne continuous_density.continuousOn
  refine ⟨(t.face,x), ⟨rfl,hx⟩, (t.face,y), ⟨rfl,hy⟩, ?_⟩
  rw [area_mul_mass, angles, zone, Measure.real_def, Measure.prod_prod,
    Measure.count_singleton, one_mul]
  have v : volume s = ENNReal.ofReal (2*w) := by
    rw [Real.volume_Icc, show c + w - (c-w) = 2*w by ring]
  have E : edge s = ∫⁻ z in s, ENNReal.ofReal (density z) := by
    rw [edge, withDensity_apply _ measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left (interval_subset hz)]
  constructor
  · rw [← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),
      ENNReal.ofReal_mul (density_pos x).le, ← v, ← setLIntegral_const, E]
    exact setLIntegral_mono' measurableSet_Icc (fun z hz => ENNReal.ofReal_le_ofReal (hmin hz))
  · rw [← ENNReal.toReal_ofReal (mul_nonneg (density_pos y).le (by positivity))]
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
    rw [E, ENNReal.ofReal_mul (density_pos y).le, ← v, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Icc (fun z hz => ENNReal.ofReal_le_ofReal (hmax hz))

lemma mass_zone_pos {c w} (hz : t.zone c w ⊆ arc) (hw : 0 < w) :
    0 < ω.real (t.zone c w) := by
  obtain ⟨_,_,_,_,h,_⟩ := density_bounds hz hw.le
  exact pos_of_mul_pos_right ((mul_pos (density_pos _) (by positivity)).trans_le h) area_pos.le

lemma mass_zone_ratio {c d w k δ} (hw : 0 ≤ w) (hk : 0 ≤ k)
    (hz : t.zone c w ⊆ arc) (hz' : t.zone d (k*w) ⊆ arc)
    (hd : ∀ x ∈ t.zone c w, ∀ y ∈ t.zone d (k*w), |x.2 - y.2| ≤ δ) :
    ω.real (t.zone d (k*w)) ∈
      Icc ((1 - 8 * δ) * k * ω.real (t.zone c w))
          ((1 + 8 * δ) * k * ω.real (t.zone c w)) := by
  obtain ⟨a,ha,b,hb,la,ub⟩ := density_bounds hz hw
  obtain ⟨x,hx,y,hy,lx,uy⟩ := density_bounds hz' (mul_nonneg hk hw)
  have δ0 := (abs_nonneg _).trans (hd a ha x hx)
  have ab := density_compare (mem_arc.mp (hz' hy)) (mem_arc.mp (hz ha)) (hd a ha y hy)
  have ba := density_compare (mem_arc.mp (hz hb)) (mem_arc.mp (hz' hx))
    ((abs_sub_comm ..).trans_le (hd b hb x hx))
  constructor
  · suffices h : k * ω.real (t.zone c w) ≤ (1+8*δ) * ω.real (t.zone d (k*w)) by
      rw [mul_assoc]
      rcases le_total (1 - 8*δ) 0 with h0 | h0
      · exact (mul_nonpos_of_nonpos_of_nonneg h0 (mul_nonneg hk measureReal_nonneg)).trans
          measureReal_nonneg
      · refine (mul_le_mul_of_nonneg_left h h0).trans ?_
        rw [← mul_assoc]
        exact mul_le_of_le_one_left measureReal_nonneg (by linarith [sq_nonneg δ])
    rw [← mul_le_mul_iff_right₀ area_pos, mul_left_comm area k, mul_left_comm area]
    refine (mul_le_mul_of_nonneg_left ub hk).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lx (by positivity : 0 ≤ 1+8*δ))
    convert mul_le_mul_of_nonneg_right ba (by positivity : 0 ≤ 2*(k*w)) using 1 <;> ring
  · rw [← mul_le_mul_iff_right₀ area_pos, mul_left_comm area (_*k)]
    refine uy.trans (le_trans ?_ (mul_le_mul_of_nonneg_left la (by positivity)))
    exact (mul_le_mul_of_nonneg_right ab (by positivity)).trans_eq (by ring)

lemma mass_zone_compare {c d w δ} (hw : 0 ≤ w) (hz : t.zone c w ⊆ arc) (hz' : t.zone d w ⊆ arc)
    (hd : ∀ x ∈ t.zone c w, ∀ y ∈ t.zone d w, |x.2 - y.2| ≤ δ/8) :
    |ω.real (t.zone d w) - ω.real (t.zone c w)| ≤ δ * ω.real (t.zone c w) := by
  have h := mass_zone_ratio (δ := δ / 8) (d := d) hw zero_le_one hz
  rw [one_mul] at h
  obtain ⟨l,u⟩ := h hz' hd
  rw [abs_le]
  constructor <;> linarith

end Template

lemma area_lower : 1/8 ≤ area := by
  let t : Template 0 := ⟨0,0⟩
  have hz : t.zone 0 1 ⊆ arc := by
    rw [Template.zone, zero_sub, zero_add]
    exact fun _ h => ⟨trivial,h.2⟩
  obtain ⟨x,hx,_,_,h,_⟩ := Template.density_bounds hz zero_le_one
  calc
    (1:ℝ)/8 ≤ density x.2 * (2*1) := by linarith [density_lower (mem_arc.mp (hz hx))]
    _ ≤ _ := h.trans (mul_le_of_le_one_right area_pos.le measureReal_le_one)

/-- Side length measure on the square. -/
def sideMeasure : Measure Angle :=
  Measure.count.prod (volume.restrict (Icc (-1) 1))

instance : IsFiniteMeasure sideMeasure := by unfold sideMeasure; infer_instance

lemma sideMeasure_univ : sideMeasure.real univ = 8 := by
  rw [Measure.real_def, ← univ_prod_univ, sideMeasure, Measure.prod_prod,
    Measure.count_univ, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num [Face]

lemma Template.sideMeasure_zone {X : ℝ} {t : Template X} {c w} (hz : t.zone c w ⊆ arc)
    (hw : 0 ≤ w) : sideMeasure.real (t.zone c w) = 2*w := by
  rw [Measure.real_def, sideMeasure, zone, Measure.prod_prod, Measure.count_singleton, one_mul,
    Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left (interval_subset hz),
    Real.volume_Icc, show c+w-(c-w)=2*w by ring, ENNReal.toReal_ofReal (by positivity)]

lemma angles_le_sideMeasure : angles ≤ sideMeasure := by
  unfold angles edge sideMeasure
  apply Measure.prod_mono le_rfl
  apply le_trans _ (le_of_eq withDensity_one)
  exact withDensity_mono (Filter.Eventually.of_forall fun x =>
    (ENNReal.ofReal_le_ofReal (density_le x)).trans_eq ENNReal.ofReal_one)

lemma mass_le_length (s) : ω.real s ≤ 8 * sideMeasure.real s := by
  have h : 1/8 * ω.real s ≤ sideMeasure.real s := calc
    (1:ℝ)/8 * ω.real s ≤ area * ω.real s :=
      mul_le_mul_of_nonneg_right area_lower measureReal_nonneg
    _ ≤ _ := by
      rw [area_mul_mass]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (angles_le_sideMeasure s)
  linarith

lemma sum_mass_lower {ι : Type*} [Fintype ι] {f : ι → Set Angle}
    (hf : Pairwise fun i j => Disjoint (f i) (f j)) (hm : ∀ i, MeasurableSet (f i))
    {w : ℝ} (hl : ∀ i, sideMeasure.real (f i) = w) :
    (∑ i, ω.real (f i)) ∈ Icc (1 - 8 * (8 - Fintype.card ι * w)) 1 := by
  have h := mass_le_length (⋃ i, f i)ᶜ
  have hu := MeasurableSet.iUnion hm
  rw [measureReal_compl hu, probReal_univ, measureReal_compl hu, sideMeasure_univ] at h
  rw [← measureReal_iUnion_fintype hf hm]
  refine ⟨?_, measureReal_le_one⟩
  have : sideMeasure.real (⋃ i, f i) = Fintype.card ι * w := by
    rw [measureReal_iUnion_fintype hf hm]
    simp [hl]
  rwa [sub_le_comm, ← this]

end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
