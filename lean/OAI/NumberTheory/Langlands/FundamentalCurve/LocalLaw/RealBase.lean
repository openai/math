module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FiniteBase
public import OAI.NumberTheory.Langlands.MatrixLieAlgebra

/-!
# Real time coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open MeasureTheory.Langlands

open Set Filter Topology _root_.MeasureTheory
open scoped Pointwise ENNReal

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

/-- Address off time zero. -/
def off : Set D := {x | time x ≠ 0}

lemma isOpen_off : IsOpen (off (D := D)) :=
  isOpen_ne_fun continuous_time continuous_const

lemma inv_off {x : D} (hx : x ∈ off) : x⁻¹ ∈ off := by simpa [off] using hx

lemma off_sub : (off : Set D) ⊆ {1}ᶜ :=
  fun _ hx h => hx ((mem_singleton_iff.mp h).symm ▸ time_one)

variable (D) in
abbrev AtInfinity := Fact (RealHyp D)

variable [AtInfinity D]

variable (D) in
lemma realHyp : RealHyp D := Fact.out

omit [AtInfinity D] in
variable (D) in
/-- Dimension used in the cost model at infinity.
`addrHomeo` identifies the group with real time times the
compact Lie group `kerTime D`. -/
def localDim : ℕ := Module.finrank ℝ (LieAlg (kerTime D)) + 1

lemma allowed_one : allowed (D := D) 1 1 = off := by
  ext
  simp [allowed,(realHyp D).period_eq,off,scale,eq_comm (a := (1:ℝ))]

variable (D) in
def shift : ℝ → D := (realHyp D).central.choose

lemma continuous_shift : Continuous (shift D) := (realHyp D).central.choose_spec.1

lemma shift_add (t s : ℝ) : shift D (t+s) = shift D t * shift D s :=
  (realHyp D).central.choose_spec.2.1 t s

@[simp] lemma shift_zero : shift D 0 = 1 := by
  simpa using (shift_add (D:=D) 0 0).symm

@[simp] lemma shift_neg (t : ℝ) : shift D (-t) = (shift D t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← shift_add,neg_add_cancel,shift_zero])

@[simp] lemma time_shift (t : ℝ) : time (shift D t) = t :=
  (realHyp D).central.choose_spec.2.2.1 t

lemma shift_comm (t : ℝ) (x : D) : x * shift D t = shift D t * x :=
  Subgroup.mem_center_iff.mp ((realHyp D).central.choose_spec.2.2.2 t) x

/-- Angular part. -/
def ang (x : D) : kerTime D :=
  ⟨shift D (-time x) * x, by simp [mem_kerTime,time_mul]⟩

lemma continuous_ang : Continuous (ang (D:=D)) :=
  ((continuous_shift.comp continuous_time.neg).mul continuous_id).subtype_mk _

/-- Address in time-angle coordinates. -/
def addr (t : ℝ) (l : kerTime D) := shift D t * (l:D)

@[simp] lemma addr_zero (l : kerTime D) : addr 0 l = (l:D) := by simp [addr]

@[simp] lemma addr_one (t : ℝ) : addr t (1:kerTime D) = shift D t := by simp [addr]

@[simp] lemma time_addr (t : ℝ) (l : kerTime D) : time (addr t l) = t := by simp [addr,time_mul]

@[simp] lemma ang_addr (t : ℝ) (l : kerTime D) : ang (addr t l) = l := by
  apply Subtype.ext
  simp [ang]; simp [addr]

@[simp] lemma addr_ang (x : D) : addr (time x) (ang x) = x := by simp [addr, ang]

lemma addr_mul (s t : ℝ) (l k : kerTime D) : addr s l * addr t k = addr (s+t) (l*k) := by
  rw [addr,addr,addr,← mul_assoc,mul_assoc _ _ (shift D t),shift_comm t (l:D),
    shift_add,Subgroup.coe_mul]
  simp only [mul_assoc]

lemma inv_addr (t : ℝ) (l : kerTime D) : (addr t l)⁻¹ = addr (-t) l⁻¹ := by
  symm
  exact eq_inv_of_mul_eq_one_left (by rw [addr_mul]; simp)

lemma ang_mul (x y : D) : ang (x*y) = ang x * ang y := by
  conv_lhs => rw [← addr_ang x, ← addr_ang y, addr_mul, ang_addr]

@[simp] lemma ang_one : ang (1 : D) = 1 := by simpa using ang_addr 0 (1 : kerTime D)

@[simp] lemma ang_inv (x : D) : ang x⁻¹ = (ang x)⁻¹ := by
  conv_lhs => rw [← addr_ang x, inv_addr, ang_addr]

variable (D) in
/-- Homeomorphism from product coordinates. -/
def addrHomeo : ℝ × kerTime D ≃ₜ D where
  toFun p := addr p.1 p.2
  invFun x := (time x, ang x)
  left_inv _ := by simp
  right_inv := addr_ang
  continuous_toFun := (continuous_shift.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := continuous_time.prodMk continuous_ang

lemma continuous_addr : Continuous (Function.uncurry (addr (D:=D))) :=
  (addrHomeo D).continuous

scoped instance : (comap (time : D → ℝ) atTop).NeBot := by
  have t : Tendsto (shift D) atTop (comap time atTop) := by
    simp [tendsto_comap_iff,Function.comp_def]; exact tendsto_id
  exact t.neBot

lemma dense_off : Dense (off : Set D) := by
  intro x
  by_cases h : time x ≠ 0
  · exact subset_closure h
  rw [not_ne_iff] at h
  have t : Tendsto (fun t => shift D t * x) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((continuous_shift.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const x
  refine mem_closure_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simpa [off,time_mul,h] using ht.ne'

lemma lintegral_vol {f : D → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂vol = ∫⁻ t, ∫⁻ l, f (addr t l) ∂(haarProb _) := by
  let μ := haarProb (kerTime D)
  have m : Measurable (fun t => ∫⁻ l, f (addr t l) ∂μ) :=
    (hf.comp continuous_addr.measurable).lintegral_prod_right'
  rw [← (realHyp D).volume, lintegral_map m continuous_time.measurable]
  calc
    _ = ∫⁻ l : kerTime D, ∫⁻ x, f ((l : D)*x) ∂vol ∂μ := by
        simp_rw [lintegral_mul_left_eq_self]
        simp [μ]
    _ = ∫⁻ x, ∫⁻ l : kerTime D, f ((l : D)*x) ∂μ ∂vol :=
        lintegral_lintegral_swap (hf.comp ((measurable_subtype_coe.comp measurable_fst).mul
          measurable_snd)).aemeasurable
    _ = _ := lintegral_congr fun x => by
        have eq (l : kerTime D) : (l : D)*x = addr (time x) (l * ang x) := by
          simpa using addr_mul 0 (time x) l (ang x)
        simp_rw [eq]
        exact lintegral_mul_right_eq_self (fun l => f (addr (time x) l)) _

lemma vol_eq_map :
    vol = (MeasureTheory.volume.prod (haarProb _)).map (addrHomeo D) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_vol hf, lintegral_map hf (addrHomeo D).measurable]
  exact (lintegral_prod _ (hf.comp (addrHomeo D).measurable).aemeasurable).symm

/-- The self-to-volume ratio is larger than any constant somewhere
at small positive time. -/
lemma exists_large_ratio {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∃ B : Set D, MeasurableSet B ∧ B ⊆ time ⁻¹' Ioo 0 b ∧ ENNReal.ofReal c * vol B < lam B := by
  obtain ⟨H,_,h⟩ := (realHyp D).plus
  obtain ⟨d,hd,cd⟩ := (exists_gt (max 0 c)).imp (fun _ => max_lt_iff.mp)
  let a := min b (1 / (2*d))
  let J := Ioo 0 a
  have m := (continuous_time (D:=D)).measurable
  refine ⟨time ⁻¹' J, m measurableSet_Ioo, preimage_mono (Ioo_subset_Ioo le_rfl (min_le_left ..)), ?_⟩
  rw [← Measure.map_apply m measurableSet_Ioo, (realHyp D).volume]
  have pos : 0 < volume J := by
    have : 0 < a := lt_min hb (by positivity)
    simp [J,this]
  calc
    _ < ENNReal.ofReal d * volume J :=
      (ENNReal.mul_lt_mul_iff_left pos.ne' measure_Ioo_lt_top.ne).mpr
        ((ENNReal.ofReal_lt_ofReal_iff hd).mpr cd)
    _ ≤ ((lam.restrict (H : Set D)).map time) J := by
      have s : J ⊆ Ioi 0 := Ioo_subset_Ioi_self
      refine le_trans ?_ (Measure.restrict_le_self (s := Ioi 0) _)
      rw [h,withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left s, ← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioo)] with t ht
      apply ENNReal.ofReal_le_ofReal
      have e : 0 < 1 - Real.exp (-t) := by simpa using ht.1
      apply (le_div_iff₀ (by positivity)).mpr
      rw [← mul_assoc,mul_comm d,mul_comm _ (1 - _)]
      apply (le_div_iff₀ (by positivity)).mp
      exact le_trans (by linarith only [Real.add_one_le_exp (-t)]) (le_trans ht.2.le (min_le_right ..))
    _ ≤ _ := by rw [Measure.map_apply m measurableSet_Ioo]; exact Measure.restrict_le_self _

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
