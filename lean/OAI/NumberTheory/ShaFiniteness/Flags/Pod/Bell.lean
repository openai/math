module

public import OAI.NumberTheory.ShaFiniteness.Flags.Pod.Stat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
  {c : Book V}
variable {L : Type*} [RankLat L] {ρ : GateAction L} {S : CompleteSublattice L}
  (P : Panels c ρ S)

def bell (L : Type*) [RankLat L] (v : Vec) : Measure ℝ :=
  ENNReal.ofReal (total L) • gaussianReal 0 (varianceBits v).toNNReal

instance (v) : IsFiniteMeasure (bell L v) := by unfold bell; infer_instance

lemma bell_mass (v) : (bell L v).real univ = total L := by
  simp [bell,Measure.real,total_nonneg]

lemma variance_pos {v} (h : v ≠ 0) : 0 < varianceBits v := by
  unfold varianceBits
  refine mul_pos (Real.log_pos (by norm_num)) ?_
  exact Finset.sum_pos (fun i hi => sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) (by simpa)

lemma bell_neg (v) : (bell L v).map (fun x => -x) = bell L (-v) := by
  unfold bell
  rw [Measure.map_smul, gaussianReal_map_neg]
  · simp [varianceBits]
  · fun_prop

instance bell_atomless (v) [NeZero v] : NullSingletonClass (bell L v) := by
  have hv := variance_pos (NeZero.ne v)
  unfold bell
  have := nullSingletonClass_gaussianReal (μ := 0) (v := (varianceBits v).toNNReal) (by positivity)
  exact ⟨by simp⟩

lemma bell_memLp (v) : MemLp id 2 (bell L v) := by
  apply MemLp.smul_measure
  · simpa using memLp_id_gaussianReal (μ := 0) (v := (varianceBits v).toNNReal) 2
  · exact ENNReal.ofReal_ne_top

lemma callSq_int (v) (a) : Integrable (fun z => callSq z a) (bell L v) :=
  (((bell_memLp v).add (memLp_const a)).sup (memLp_const 0)).integrable_sq

lemma callSq_eq (v) (a) :
    ∫ z, callSq z a ∂bell L v =
    total L * Normal.tail (Real.sqrt (varianceBits v)) a ^ 2 := by
  have e := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt (varianceBits v))
  rw [mul_zero,mul_one, show NNReal.mk (Real.sqrt (varianceBits v) ^ 2) (sq_nonneg _) =
      (varianceBits v).toNNReal by
        ext; simp [Real.sq_sqrt (varianceBits_nonneg v),varianceBits_nonneg v]] at e
  rw [bell, integral_smul_measure, ENNReal.toReal_ofReal (total_nonneg _), ← e,
    integral_map (by fun_prop) (by unfold callSq; fun_prop), Normal.tail_sq]; rfl

namespace Panels

lemma tail_stat (v w) (a) :
    P.Moment (1,v) (1,w) (fun z => callSq (z.1-z.2) a)
      (∫ z, callSq z a ∂bell L (v-w)) := by
  refine ⟨_,?_, fun l => Stat.tail _⟩
  simp only [raw, relay_one]
  refine ⟨by legal, _, ?_,callSq_eq _ _⟩
  have h := c.law (vector_mod v) (vector_mod w) (show precision.Mod (std a) by trop)
  rw [vector_sigma] at h
  apply HasSt.val.mp; apply (HasSt.of_std _).of_approx
  have eq (z : ℝ) : Normal.htail (std z) (std a) ^ 2 = std (Normal.tail z a ^ 2) := by
    standardize; rfl
  rw [eq,show G.res (std a) = G.ofReal a from Scale.res_val (G.ofReal a)] at h
  trop

def secondDiff (s t z : ℝ) :=
  (callSq z (-s) - callSq z (-((s+t)/2))) -
    (callSq z (-((s+t)/2)) - callSq z (-t))

def heightSq (s t : ℝ) := (t-s)^2 / 2

open Classical in
private lemma second_bounds {s t} (h : s < t) (z : ℝ) :
    heightSq s t * (Ici t).indicator 1 z ≤ secondDiff s t z ∧
    secondDiff s t z ≤ heightSq s t * (Ici s).indicator 1 z := by
  rcases lt_or_ge z s with zs|zs
  · simp [secondDiff,callSq,max_eq_right (by linarith : z + -s ≤ 0),
        max_eq_right (by linarith : z + -((s+t)/2) ≤ 0),
        max_eq_right (by linarith : z + -t ≤ 0), zs.not_ge, (zs.trans h).not_ge]
  unfold secondDiff heightSq callSq
  rw [max_eq_left (by linarith : 0 ≤ z + -s),
    Set.indicator_of_mem (mem_Ici.mpr zs)]
  rcases le_or_gt t z with tz|tz
  · rw [max_eq_left (by linarith : 0 ≤ z + -t),
      max_eq_left (by linarith : 0 ≤ z + -((s+t)/2)),
      Set.indicator_of_mem (mem_Ici.mpr tz)]
    simp only [Pi.one_apply]; constructor <;> linarith
  rw [max_eq_right (by linarith : z + -t ≤ 0),
      Set.indicator_of_notMem (mt mem_Ici.mp tz.not_ge), Pi.one_apply]
  rcases le_total z ((s+t)/2) with h' | h'
  · rw [max_eq_right (by linarith : z + -((s+t)/2) ≤ 0)]
    have : (z-s)^2 ≤ ((t-s)/2)^2 := by gcongr; linarith
    constructor <;> nlinarith [sq_nonneg (z-s)]
  · rw [max_eq_left (by linarith : 0 ≤ z + -((s+t)/2))]
    have : (t-z)^2 ≤ ((t-s)/2)^2 := by gcongr; linarith
    constructor <;> nlinarith [sq_nonneg (t-z)]

end Panels

lemma le_mass_tail {μ : Measure ℝ} [IsFiniteMeasure μ] {t r : ℝ}
    (h : ∀ s < t, r ≤ μ.real (Ici s)) : r ≤ μ.real (Ici t) := by
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  let I := {q : ℚ // (q : ℝ) < t}
  have ne : Nonempty I := let ⟨q,h⟩ := exists_rat_lt t; ⟨⟨q,h⟩⟩
  have anti : Antitone (fun q : I => Ici ((q.1 : ℚ):ℝ)) :=
    fun p q h => Ici_subset_Ici.mpr (by exact_mod_cast show p.1 ≤ q.1 from h)
  have e : Ici t = ⋂ q : I, Ici ((q.1 : ℚ):ℝ) := by
    ext x; simp only [mem_iInter,mem_Ici]
    refine ⟨fun h q => q.2.le.trans h, fun h => le_of_not_gt fun k => ?_⟩
    obtain ⟨q,hx,hq⟩ := exists_rat_btwn k
    exact hx.not_ge (h ⟨q,hq⟩)
  rw [e, anti.measure_iInter (fun _ => measurableSet_Ici.nullMeasurableSet)
    ⟨Classical.arbitrary _, measure_ne_top _ _⟩]
  exact le_iInf fun q => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (h _ q.2)

namespace Panels

lemma moment_diff (v w) (s t) :
    P.Moment (1,v) (1,w) (fun z => secondDiff s t (z.1-z.2))
      (∫ z, secondDiff s t z ∂bell L (v-w)) := by
  unfold secondDiff
  have d a b : Integrable (fun z => callSq z a - callSq z b) (bell L (v-w)) :=
    (callSq_int _ _).sub (callSq_int _ _)
  rw [integral_sub (d _ _) (d _ _),
    integral_sub (callSq_int _ _) (callSq_int _ _), integral_sub (callSq_int _ _) (callSq_int _ _)]
  exact ((P.tail_stat _ _ _).sub (P.tail_stat _ _ _)).sub
    ((P.tail_stat _ _ _).sub (P.tail_stat _ _ _))

lemma upper {v w} {s : Set (ℝ × ℝ)} {r : ℝ}
    (m : P.Moment (1,v) (1,w) (s.indicator 1) r) (t : ℝ)
    (h : ∀ z ∈ s, t ≤ z.1-z.2) :
    r ≤ (bell L (v-w)).real (Ici t) := by
  refine le_mass_tail fun u hu => ?_
  have pos : 0 < heightSq u t := by unfold heightSq; positivity
  apply le_of_mul_le_mul_left _ pos
  refine le_trans ((m.smul _).mono (P.moment_diff v w u t) (fun z => ?_)) ?_
  · simp only [Pi.smul_apply,smul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ pos.le) (second_bounds hu _).1
    by_cases hz : z ∈ s
    · simp [hz, h z hz]
    · simp [hz]; exact indicator_nonneg (fun _ _ => zero_le_one) _
  rw [← integral_indicator_one measurableSet_Ici, ← integral_const_mul]
  exact integral_mono
    (((callSq_int _ _).sub (callSq_int _ _)).sub ((callSq_int _ _).sub (callSq_int _ _)))
    (((integrable_const _).indicator measurableSet_Ici).const_mul _)
    (fun z => (second_bounds hu _).2)

lemma gap_tail (v w) (x y) :
    gap (P.panel (1,v,x)) (P.panel (1,w,y)) ≤
    (bell L (v-w)).real (Ici (x-y)) :=
  P.upper (P.moment_rect (1,v) (1,w) x y) _ (fun _ h =>
    sub_le_sub (mem_Ici.mp h.1) (mem_Iio.mp h.2).le)

lemma panel_len (v) (x) : len (P.panel (1,v,x)) = (bell L v).real (Ici x) := by
  rcases eq_or_ne v 0 with rfl|hv
  · by_cases hx : x ≤ 0 <;> simp [bell,Measure.real,P.panel_zero,hx,total_nonneg]
  let : NeZero v := ⟨hv⟩
  apply le_antisymm
  · refine le_mass_tail fun s hs => ?_
    simpa [P.panel_zero,(sub_pos.mpr hs).not_ge,gap_eq] using P.gap_tail v 0 x (x-s)
  · have h := P.gap_tail 0 v 0 x
    rw [gap_eq,P.panel_zero, ite_eq_left le_rfl, len_top,top_inf_eq, zero_sub,zero_sub,
      ← bell_neg, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ici] at h
    have e : (fun z : ℝ => -z) ⁻¹' Ici (-x) = (Ioi x)ᶜ := by ext; simp
    rw [e, ← Measure.real, measureReal_compl measurableSet_Ioi,bell_mass,
      Measure.real, measure_congr Ioi_ae_eq_Ici] at h
    exact (sub_le_sub_iff_left _).mp h

end Panels
end OAI.NumberTheory.ShaFiniteness.Pod
