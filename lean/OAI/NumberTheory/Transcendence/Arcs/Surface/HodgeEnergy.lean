module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.GeometryAction

public import OAI.NumberTheory.Transcendence.Arcs.Surface.HodgeLifts
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Energy in centered and flat charts

Finite-energy forms. Change of variables for area.
-/

@[expose] public section
noncomputable section

open Topology Filter Set MeasureTheory

namespace OAI.NumberTheory.Transcendence.Arcs.Surface

open Analytic
open scoped ComplexConjugate
open Complex (I)

namespace Raw

open scoped ENNReal

variable {B : Profile} {α β : Raw B} {c d : Cocycle B.X ℂ}
  {x : B.X} {e : OpenPartialHomeomorph B.X ℂ}

lemma Nice.measurable_D (hc : α.Nice c) : StronglyMeasurable (α.D c) := by
  borelize (ℂ →L[ℝ] ℂ)
  exact (hc.continuousOn_D.measurable_of_countable_compl
    (by simpa using B.finite.countable)).stronglyMeasurable

section Chart
variable [Geometry] {s : Set B.X}

def weight (x : B.X) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖(B.k x : ℂ) * z ^ (B.k x - 1)‖ ^ 2)

lemma map_chart (he : Centered B α.c x e) (hs : s ⊆ e.source) (hm : MeasurableSet s) :
    Measure.map e (α.vol.restrict s) =
      (volume.restrict (e '' s)).withDensity (weight x) := by
  ext t ht
  have h : e.symm '' (t ∩ e '' s) = e ⁻¹' t ∩ s := by
    ext y
    constructor
    · rintro ⟨_, ⟨ht, z,hz,rfl⟩, rfl⟩
      rw [e.left_inv (hs hz)]
      exact ⟨ht,hz⟩
    · rintro ⟨ht,hy⟩
      exact ⟨_, ⟨ht,_,hy,rfl⟩, e.left_inv (hs hy)⟩
  have htm := ht.inter (meas_image_oph e hm hs)
  have hm' : MeasurableSet (e ⁻¹' t ∩ s) := h ▸ meas_image_oph e.symm htm
    (by rintro _ ⟨-,_,hy,rfl⟩; exact e.map_source (hs hy))
  rw [Measure.map_apply_of_aemeasurable ((e.continuousOn.mono hs).aemeasurable hm) ht,
    Measure.restrict_apply' hm, α.vol_uniformizer he (inter_subset_right.trans hs) hm',
    image_preimage_inter, withDensity_apply _ ht, Measure.restrict_restrict ht]
  rfl

lemma ae_chart (he : Centered B α.c x e) (hs : s ⊆ e.source) (hm : MeasurableSet s)
    {P : B.X → Prop} (h : ∀ᵐ z ∂(volume.restrict (e '' s)), P (e.symm z)) :
    ∀ᵐ y ∂α.vol.restrict s, P y := by
  have h' : ∀ᵐ z ∂(Measure.map e (α.vol.restrict s)), P (e.symm z) := by
    rw [map_chart he hs hm]
    exact (withDensity_absolutelyContinuous ..).ae_le h
  filter_upwards [ae_of_ae_map ((e.continuousOn.mono hs).aemeasurable hm) h',
    ae_restrict_mem hm] with y hy hs'
  rwa [e.left_inv (hs hs')] at hy

lemma lintegral_chart (he : Centered B α.c x e) (hs : s ⊆ e.source) (hm : MeasurableSet s)
    {F : B.X → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y in s, F y ∂α.vol) = ∫⁻ z in e '' s, weight x z * F (e.symm z) := by
  have ha := hF.comp_aemeasurable ((e.symm.continuousOn.mono
    (image_subset_iff.mpr (fun _ hy => e.map_source (hs hy)))).aemeasurable
    (μ := volume) (meas_image_oph e hm hs))
  have hw : Continuous (weight x) := by unfold weight; apply ENNReal.continuous_ofReal.comp; fun_prop
  refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul₀ hw.measurable.aemeasurable ha)
  rw [← map_chart he hs hm, lintegral_map' _ ((e.continuousOn.mono hs).aemeasurable hm)]
  · exact setLIntegral_congr_fun hm fun _ hy => congrArg F (e.left_inv (hs hy)).symm
  · rw [map_chart he hs hm]
    exact ha.mono_ac (withDensity_absolutelyContinuous ..)

omit [Geometry] in
lemma Nice.fderiv_chart (hc : α.Nice c) (he : Centered B α.c x e)
    {f : B.X → ℂ} {z} (hz : z ∈ e.target) (hx : e.symm z ∉ B.marks)
    (hf : Local c f (e.symm z)) :
    DifferentiableAt ℝ (f ∘ e.symm) z ∧
      ‖fderiv ℝ (f ∘ e.symm) z‖ =
        ‖(B.k x : ℂ) * z ^ (B.k x - 1)‖ * ‖α.D c (e.symm z)‖ := by
  let a := (B.k x : ℂ) * z ^ (B.k x - 1)
  have h := hc.chain (e.symm.continuousAt hz) hx hf
    ⟨_, e.open_source.mem_nhds (e.map_target hz), he.prim⟩
    (((hasDerivAt_pow _ z).hasFDerivAt.restrictScalars ℝ).congr_of_eventuallyEq
      ((e.symm.eventually_left_inverse hz).mono fun _ hw => congrArg (· ^ B.k x) hw))
  let L := α.D c (e.symm z)
  let M := fderiv ℝ (f ∘ e.symm) z
  have hm (w) : M w = L (w*a) := congrArg (fun (g : ℂ →L[ℝ] ℂ) => g w) h.fderiv
  refine ⟨h.differentiableAt, show ‖M‖ = ‖a‖ * ‖L‖ from le_antisymm
    (M.opNorm_le_bound (by positivity) fun w => by
      rw [hm]
      exact (L.le_opNorm _).trans (by rw [norm_mul]; exact le_of_eq (by ring))) ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  refine (le_div_iff₀' (norm_pos_iff.mpr ha)).mp (L.opNorm_le_bound (by positivity) ?_)
  intro w
  simpa only [hm, div_mul_cancel₀ _ ha, norm_div, div_mul_eq_mul_div, mul_div_assoc]
    using M.le_opNorm (w / a)

lemma Nice.mass_chart (hc : α.Nice c) (he : Centered B α.c x e)
    (hs : s ⊆ e.source) (hm : MeasurableSet s)
    {f : B.X → ℂ} (hf : ∀ y ∈ s, Local c f y) :
    (∫⁻ y in s, ‖α.D c y‖ₑ ^ 2 ∂α.vol) =
      ∫⁻ z in e '' s, ‖fderiv ℝ (f ∘ e.symm) z‖ₑ ^ 2 := by
  rw [lintegral_chart he hs hm (hc.measurable_D.enorm.pow_const _)]
  apply lintegral_congr_ae
  have h : ∀ᵐ z : ℂ, z ∉ e '' B.marks := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using (B.finite.image e).measure_zero volume
  filter_upwards [ae_restrict_mem (meas_image_oph e hm hs), ae_restrict_of_ae h] with z hz h
  obtain ⟨y,hy,rfl⟩ := hz
  have hD := hc.fderiv_chart he (e.map_source (hs hy))
    (by rw [e.left_inv (hs hy)]; exact fun he => h ⟨_,he,rfl⟩)
    (by rw [e.left_inv (hs hy)]; exact hf y hy)
  unfold weight
  rw [← ofReal_norm, ← ofReal_norm, hD.2,
    ENNReal.ofReal_mul (norm_nonneg _), mul_pow, ENNReal.ofReal_pow (norm_nonneg _)]

end Chart

structure FiniteE (α : Raw B) (c : Cocycle B.X ℂ) : Prop where
  nice : α.Nice c
  mem : MemLp (α.D c) 2 α.vol

def size (α : Raw B) (c : Cocycle B.X ℂ) : ℝ :=
  (eLpNorm (α.D c) 2 α.vol).toReal

lemma Regular.finiteE [Geometry] {k : Reg} (hc : α.Regular k c) : α.FiniteE c := by
  let := α.plots
  have hm := hc.nice.measurable_D
  refine ⟨hc.nice, (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    (integrableOn_univ.mp (LocallyIntegrable.integrableOn_isCompact ?_ isCompact_univ))⟩
  intro x
  obtain ⟨e,he⟩ := α.isForm x
  obtain ⟨f,hf⟩ := α.local_exists c x
  obtain ⟨s,hk,hxs,hsub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem he.nhds hf.eventually))
  have hx := mem_interior_iff_mem_nhds.mp hxs
  have hs := hsub.trans interior_subset
  have hs' := hs.trans inter_subset_left
  have hi : IntegrableOn (fun z => ‖fderiv ℝ (f ∘ e.symm) z‖ ^ 2)
      (e '' s) volume := by
    refine ContinuousOn.integrableOn_compact (hk.image_of_continuousOn (e.continuousOn.mono hs')) ?_
    rintro _ ⟨y,hy,rfl⟩
    have hl : Local c f (e.symm (e y)) := by
      rw [e.left_inv (hs' hy)]
      exact (hs hy).2
    exact ((((((hc _).reg hl).smoothAt.comp (α.regAt_symm (centered_chart he)
      (e.map_source (hs' hy))).smoothAt).contDiffAt.continuousAt_fderiv
        (by simp)).norm.pow 2).continuousWithinAt)
  refine ⟨s,hx,(hm.aestronglyMeasurable.norm.pow 2), ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp_rw [enorm_pow, enorm_norm]
  rw [hc.nice.mass_chart he hs' hk.measurableSet (fun _ hy => (hs hy).2)]
  simpa using hasFiniteIntegral_iff_enorm.mp hi.2

lemma size_nonneg (α : Raw B) (c) : 0 ≤ α.size c := ENNReal.toReal_nonneg

lemma FiniteE.eLp (hc : α.FiniteE c) :
    eLpNorm (α.D c) 2 α.vol = ENNReal.ofReal (α.size c) :=
  (ENNReal.ofReal_toReal hc.mem.eLpNorm_lt_top.ne).symm

lemma FiniteE.mass (hc : α.FiniteE c) :
    (∫⁻ y, ‖α.D c y‖ₑ ^ 2 ∂α.vol) = ENNReal.ofReal (α.size c) ^ 2 := by
  rw [← hc.eLp]
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (f := α.D c) (μ := α.vol)
    (p := 2) (by norm_num) hc.mem.aestronglyMeasurable).symm

private lemma mem_add {E : Type} [NormedAddCommGroup E] {f g : B.X → E}
    (hf : MemLp f 2 α.vol) (hg : MemLp g 2 α.vol) : MemLp (f + g) 2 α.vol :=
  hf.add hg

lemma finiteE_zero [Geometry] : α.FiniteE 0 := (regular_zero (k := .hol)).finiteE

lemma FiniteE.add (hc : α.FiniteE c) (hd : α.FiniteE d) : α.FiniteE (c+d) :=
  ⟨hc.nice.add hd.nice, by
    rw [show α.D (c+d) = α.D c + α.D d from funext (hc.nice.D_add hd.nice)]
    exact mem_add hc.mem hd.mem⟩

lemma FiniteE.sub (hc : α.FiniteE c) (hd : α.FiniteE d) : α.FiniteE (c-d) :=
  ⟨hc.nice.sub hd.nice, by
    rw [show α.D (c-d) = α.D c - α.D d from funext (hc.nice.D_sub hd.nice)]
    exact hc.mem.sub hd.mem⟩

lemma Nice.D_smul_fun (hc : α.Nice c) (a : ℂ) : α.D (a • c) = a • α.D c :=
  funext (hc.D_smul a)

lemma Nice.size_smul (hc : α.Nice c) (a : ℂ) : α.size (a • c) = ‖a‖ * α.size c := by
  rw [size, size, hc.D_smul_fun]
  refine (congrArg ENNReal.toReal (eLpNorm_const_smul a (α.D c) 2 α.vol)).trans ?_
  simp [ENNReal.toReal_mul]

lemma FiniteE.smul (hc : α.FiniteE c) (a : ℂ) : α.FiniteE (a • c) :=
  ⟨hc.nice.smul _, by rw [hc.nice.D_smul_fun]; exact hc.mem.const_smul a⟩

lemma FiniteE.star (hc : α.FiniteE c) : α.FiniteE (Star.star c) := by
  refine ⟨hc.nice.star, hc.mem.mono hc.nice.star.measurable_D.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)⟩
  rw [hc.nice.D_star]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun z => by simpa using (α.D c x).le_opNorm z)

lemma FiniteE.realPart (hc : α.FiniteE c) : α.FiniteE c.realPart :=
  (hc.add hc.star).smul _

lemma FiniteE.trans (hc : β.FiniteE c) (h : α.Nice β.c) {K C : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, ‖α.D β.c x‖ ≤ K) (hC : 0 < C)
    (hμ : α.vol ≤ ENNReal.ofReal (C ^ 2) • β.vol) :
    α.FiniteE c ∧ α.size c ≤ K * (C * β.size c) := by
  have hs := β.size_nonneg c
  have hm := hc.nice.trans h
  have hd : eLpNorm (α.D c) 2 α.vol ≤ ENNReal.ofReal (K * (C * β.size c)) := by
    calc
      _ ≤ eLpNorm (K • (fun x => ‖β.D c x‖)) 2 α.vol :=
        eLpNorm_mono_ae_real hm.measurable_D.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [hc.nice.D_trans h, Pi.smul_apply, smul_eq_mul, mul_comm]
          exact (ContinuousLinearMap.opNorm_comp_le ..).trans
            (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)))
      _ ≤ _ := by
        refine (eLpNorm_mono_measure _ hμ).trans (le_of_eq ?_)
        rw [eLpNorm_const_smul, eLpNorm_norm,
          eLpNorm_smul_measure_of_ne_zero (by positivity), hc.eLp,
          smul_eq_mul, ENNReal.ofReal_pow hC.le,
          show (1/(2:ℝ≥0∞)).toReal = ((2:ℕ):ℝ)⁻¹ by simp,
          ENNReal.pow_rpow_inv_natCast (by decide),
          ENNReal.ofReal_mul hK, ENNReal.ofReal_mul hC.le,
          Real.enorm_of_nonneg hK]
        exact hc.mem.aestronglyMeasurable.smul_measure _
  exact ⟨⟨hm, hd.trans_lt ENNReal.ofReal_lt_top⟩,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd).trans_eq
      (ENNReal.toReal_ofReal (by positivity))⟩

open SL2

lemma nice_sl (α : Raw B) (g : G) : α.Nice (g • α).c :=
  α.nice_self.map (act g)

lemma D_sl (α : Raw B) (g : G) (hx : x ∉ B.marks) :
    α.D (g • α).c x = act g := by
  rw [sl_c, α.nice_self.D_map, α.D_self hx]
  rfl

lemma Nice.D_sl (hc : α.Nice c) (g : G) (x) :
    (g • α).D c x = (α.D c x).comp (act g⁻¹) := by
  by_cases hx : x ∈ B.marks
  · simp [D_mark hx]
  have h : (g • α).Nice α.c := by simpa using (g • α).nice_sl g⁻¹
  have he : (g • α).D α.c x = act g⁻¹ := by
    simpa using (g • α).D_sl g⁻¹ hx
  rw [hc.D_trans h, he]

variable [Geometry]

lemma finiteE_self (α : Raw B) : α.FiniteE α.c := α.regular_self.finiteE

lemma FiniteE.deform (hc : β.FiniteE c) (h : α.Deform β) :
    α.FiniteE c ∧ α.size c ≤ 4 * β.size c := by
  obtain ⟨hn,he⟩ := hc.trans h.nice (by norm_num) h.bound (by norm_num) h.vol
  exact ⟨hn, he.trans_eq (by ring)⟩

lemma Deform.finiteE (h : α.Deform β) : α.FiniteE β.c :=
  (β.finiteE_self.deform h).1

lemma FiniteE.of_sl {g : G} (hc : (g • α).FiniteE c) :
    α.FiniteE c ∧ α.size c ≤ stretch g * (g • α).size c := by
  have hb (x) : ‖α.D (g • α).c x‖ ≤ stretch g := by
    by_cases hx : x ∈ B.marks
    · simpa [D_mark hx] using (stretch_pos g).le
    · rw [α.D_sl g hx]; exact le_rfl
  simpa using hc.trans (α.nice_sl g) (stretch_pos g).le hb one_pos (by simp [vol_sl])

lemma FiniteE.sl (hc : α.FiniteE c) (g : G) : (g • α).FiniteE c :=
  (FiniteE.of_sl (α := g • α) (g := g⁻¹) (by simpa)).1

/-! ## Area formula -/

omit [Geometry] in
lemma Nice.measurable_det (h : α.Nice c) :
    Measurable (fun x => (α.D c x).det) :=
  (ContinuousLinearMap.continuous_det.comp_stronglyMeasurable h.measurable_D).measurable

lemma Nice.volume_formula (h : α.Nice β.c) :
    β.vol = α.vol.withDensity (fun y => ENNReal.ofReal |(α.D β.c y).det|) := by
  let ν := α.vol.withDensity (fun y => ENNReal.ofReal |(α.D β.c y).det|)
  have loc (x : B.X) (hx : x ∉ B.marks) : ∃ U, IsOpen U ∧ x ∈ U ∧
      β.vol.restrict U = ν.restrict U := by
    obtain ⟨e,he,he',-⟩ := α.centered_disk x
      (B.finite.isClosed.isOpen_compl.mem_nhds hx)
    obtain ⟨w,hw,hw',-⟩ := β.centered_disk x he.nhds
    refine ⟨_,w.open_source, hw.mem, ?_⟩
    ext t ht
    let s := t ∩ w.source
    have hm : MeasurableSet s := ht.inter w.open_source.measurableSet
    have hs : s ⊆ e.source := inter_subset_right.trans hw'
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
      β.areaMeasure.chart w (hw'.trans he') (hw.regular hx) inter_subset_right]
    unfold ν
    rw [withDensity_apply _ hm, lintegral_chart he hs hm (by exact h.measurable_det.norm.ennreal_ofReal)]
    let f := e.symm.trans w
    have him : f '' (e '' s) = w '' s := by
      rw [image_image]
      exact EqOn.image_eq (fun y hy => congrArg w (e.left_inv (hs hy)))
    have hsub : e '' s ⊆ f.source := by
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨e.map_source (hs hy), show e.symm (e y) ∈ w.source by
        rw [e.left_inv (hs hy)]; exact hy.2⟩
    have hd (z) (hz : z ∈ e '' s) :
        HasFDerivWithinAt f (α.D β.c (e.symm z)) (e '' s) z := by
      have hez : z ∈ e.target := (hsub hz).1
      have hwz : e.symm z ∈ w.source := (hsub hz).2
      exact (h.chart e hez (he' (hw' hwz))
        ⟨_, w.open_source.mem_nhds hwz, hw.regular hx⟩
        ⟨_, e.open_source.mem_nhds (hw' hwz), he.regular hx⟩).hasFDerivWithinAt
    simpa [him, weight, B.k_one hx] using lintegral_image_eq_lintegral_abs_det_fderiv_mul
      volume (meas_image_oph e hm hs) hd (f.injOn.mono hsub) (fun _ => 1)
  choose U ho hu he using fun x : (B.marksᶜ : Set B.X) => loc _ x.prop
  obtain ⟨I,hI,heq⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  have sub : B.marksᶜ ⊆ ⋃ i ∈ I, U i := by
    rw [heq]
    exact fun x hx => mem_iUnion.mpr ⟨_, hu ⟨x,hx⟩⟩
  have hev : ∀ᵐ y ∂ν, y ∉ B.marks :=
    (withDensity_absolutelyContinuous ..).ae_le α.ae_off
  change β.vol = ν
  rw [← Measure.restrict_eq_self_of_ae_mem (β.ae_off.mono fun _ hy => sub hy),
    ← Measure.restrict_eq_self_of_ae_mem (hev.mono fun _ hy => sub hy)]
  exact (Measure.restrict_biUnion_congr hI).mpr (fun i _ => he i)

end Raw

/-! ## Plane algebra -/

namespace Plane

def plus : (ℂ →L[ℝ] ℂ) →L[ℂ] ℂ :=
    { toFun := fun L => (L 1 - I * L I) / 2
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring
      cont := by fun_prop }

def minus : (ℂ →L[ℝ] ℂ) →L[ℂ] ℂ :=
    { toFun := fun L => (L 1 + I * L I) / 2
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring
      cont := by fun_prop }

variable (L M : ℂ →L[ℝ] ℂ)

lemma plus_eq : plus L = (L 1 - I * L I) / 2 := rfl
lemma minus_eq : minus L = (L 1 + I * L I) / 2 := rfl

lemma split (z : ℂ) : L z = plus L * z + minus L * conj z := by
  rw [plus_eq, minus_eq, ← Complex.re_add_im z]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    show L (z.re : ℂ) = (z.re : ℂ) * L 1 by simpa using L.map_smul z.re 1,
    show L ((z.im : ℂ) * I) = (z.im : ℂ) * L I from L.map_smul z.im I]
  linear_combination (z.im : ℂ) * L I * Complex.I_mul_I

lemma unique {a b : ℂ} (h : ∀ z, L z = a * z + b * conj z) :
    plus L = a ∧ minus L = b := by
  rw [plus_eq, minus_eq, h 1, h I, map_one, Complex.conj_I]
  constructor
  · linear_combination ((b-a)/2) * Complex.I_mul_I
  · linear_combination ((a-b)/2) * Complex.I_mul_I

lemma comp : plus (L.comp M) = plus L * plus M + minus L * conj (minus M) ∧
    minus (L.comp M) = plus L * minus M + minus L * conj (plus M) := by
  apply unique
  intro z
  rw [ContinuousLinearMap.comp_apply, split L, split M]
  simp only [map_add, map_mul, starRingEnd_self_apply]
  ring

lemma norm_op : ‖L‖ = ‖plus L‖ + ‖minus L‖ := by
  apply le_antisymm
  · refine L.opNorm_le_bound (by positivity) fun z => ?_
    rw [split L]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, add_mul]
  let a := plus L
  let b := minus L
  suffices h : ∃ z : ℂ, z ≠ 0 ∧ ‖a*z + b*conj z‖ = (‖a‖ + ‖b‖) * ‖z‖ by
    obtain ⟨z,hz,he⟩ := h
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
    exact le_trans (by rw [split L]; exact he.symm.le) (L.le_opNorm z)
  by_cases ha : a = 0
  · exact ⟨1,one_ne_zero, by simp [ha]⟩
  by_cases hb : b = 0
  · exact ⟨1,one_ne_zero, by simp [hb]⟩
  obtain ⟨z,h⟩ : ∃ z : ℂ, z^2 = conj a * b := by
    exact ⟨(conj a * b) ^ ((2:ℂ)⁻¹), by rw [← Complex.cpow_ofNat_mul]; simp⟩
  have hz : z ≠ 0 := by rintro rfl; simpa [ha,hb] using h.symm
  refine ⟨z,hz, mul_right_cancel₀ (norm_ne_zero_iff.mpr hz) ?_⟩
  have he : (a*z + b*conj z) * z = b * ((‖a‖^2 + ‖z‖^2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.ofReal_add,
      ← Complex.mul_conj, ← Complex.mul_conj]
    linear_combination a * h
  rw [← norm_mul, he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hs : ‖z‖ ^ 2 = ‖a‖ * ‖b‖ := by rw [← norm_pow, h, norm_mul, Complex.norm_conj]
  linear_combination - ‖a‖ * hs

lemma plus_le : ‖plus L‖ ≤ ‖L‖ := by rw [norm_op]; simp
lemma minus_le : ‖minus L‖ ≤ ‖L‖ := by rw [norm_op]; simp

lemma det : L.det = ‖plus L‖ ^ 2 - ‖minus L‖ ^ 2 := by
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
    plus_eq, minus_eq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [LinearMap.toMatrix_apply, Complex.normSq_apply]
  ring

lemma id_pair : plus (.id ℝ ℂ) = 1 ∧ minus (.id ℝ ℂ) = 0 :=
  unique _ (by simp)

lemma conj_pair :
    plus (Complex.conjCLE.toContinuousLinearMap.comp L) = conj (minus L) ∧
    minus (Complex.conjCLE.toContinuousLinearMap.comp L) = conj (plus L) := by
  refine unique _ (fun z => ?_)
  rw [ContinuousLinearMap.comp_apply, split L]
  simp [add_comm]

lemma det_nonneg (h : ‖L - .id ℝ ℂ‖ ≤ 1) : 0 ≤ L.det := by
  rw [det]
  rw [norm_op, map_sub, map_sub, id_pair.1, id_pair.2, sub_zero] at h
  apply sub_nonneg.mpr
  apply pow_le_pow_left₀ (norm_nonneg _)
  have := norm_sub_norm_le (1:ℂ) (plus L)
  rw [norm_one, norm_sub_rev] at this
  linarith

end Plane

namespace Raw

variable [Geometry] {B : Profile} {α β : Raw B}

lemma Nice.area_eq (h : α.Nice β.c)
    (hn : ∀ᵐ x ∂α.vol, 0 ≤ (α.D β.c x).det) :
    β.area = ∫ x, (α.D β.c x).det ∂α.vol := by
  rw [area, measureReal_def, h.volume_formula, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, integral_eq_lintegral_of_nonneg_ae hn
      h.measurable_det.aestronglyMeasurable]
  exact congrArg _ (lintegral_congr_ae (hn.mono fun _ hx => congrArg _ (abs_of_nonneg hx)))

lemma Deform.area_eq (h : α.Deform β) :
    β.area = ∫ x, (α.D β.c x).det ∂α.vol := by
  apply h.nice.area_eq
  filter_upwards [α.ae_off] with x hx
  apply Plane.det_nonneg
  rw [← α.D_self hx]
  exact (h.small x).trans (by norm_num)

lemma deform_self (α : Raw B) : α.Deform α :=
  ⟨α.nice_self, fun _ => by simp, close_mono α.close_refl (by norm_num)⟩

end Raw

end OAI.NumberTheory.Transcendence.Arcs.Surface
