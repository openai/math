module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Basic
import OAI.NumberTheory.Langlands.CylExtend
import OAI.NumberTheory.Langlands.SubMeasure

/-!
# Restricting basic wave laws to open subgroups

Symmetries respect extension by zero and measure restriction. All
normalizations use the same index factor.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open MeasureTheory.Langlands

open TimeGroup Set _root_.MeasureTheory
open scoped ComplexConjugate

variable {K : Type*} [Group K] [TopologicalSpace K] (H : OpenSubgroup K)

section Extend

variable {E : Type*} [Zero E]

private lemma extend_eq {f : TimeGroup H → E} {g : TimeGroup K → E}
    (hin : ∀ z, f z = g (incl H z))
    (hout : ∀ z, z.2 ∉ H → g z = 0) :
    extend H f = g := by
  funext z
  by_cases hz : z.2 ∈ H
  · obtain ⟨x, rfl⟩ := (mem_range_incl _ _).mpr hz
    rw [extend_incl, hin]
  · rw [extend_eq_zero _ _ hz, hout _ hz]

private lemma ext_inv (f : TimeGroup H → E) :
    extend H (fun z => f z⁻¹) = fun z => extend H f z⁻¹ :=
  extend_eq H (fun z => by rw [← map_inv, extend_incl])
    fun _ hz => extend_eq_zero _ _ (by simpa using hz)

private lemma ext_even {f : TimeGroup H → E} (hf : ∀ z, f z⁻¹ = f z)
    (z : TimeGroup K) : extend H f z⁻¹ = extend H f z := by
  exact congrFun ((ext_inv H f).symm.trans (congrArg _ (funext hf))) z

private lemma ext_central (f : TimeGroup H → E) (a : TimeGroup H) :
    extend H (fun z => f (a * z * a⁻¹)) =
      fun z => extend H f (incl H a * z * (incl H a)⁻¹) := by
  refine extend_eq H (fun z => ?_) (fun z hz => extend_eq_zero _ _ ?_)
  · rw [← map_inv, ← map_mul, ← map_mul, extend_incl]
  · let b := (incl H a).2
    have hb : b ∈ H := a.2.2
    intro h
    change b * z.2 * b⁻¹ ∈ H at h
    exact hz (by simpa using H.mul_mem (H.inv_mem hb) (H.mul_mem h hb))

private lemma tsupport_ext (f : TimeGroup H → E) :
    incl H ⁻¹' tsupport (extend H f) = tsupport f := by
  unfold tsupport
  rw [(isOpenEmbedding_incl H).isOpenMap.preimage_closure_eq_closure_preimage (map_continuous _)]
  exact congrArg closure (by ext; simp)

variable (f g : TimeGroup H → ℂ)

private lemma ext_add :
    extend H (f + g) = extend H f + extend H g :=
  extend_eq H (fun _ => by simp) fun _ hz => by simp [extend_eq_zero _ _ hz]

private lemma ext_smul (c : ℂ) :
    extend H (c • f) = c • extend H f :=
  extend_eq H (fun _ => by simp) fun _ hz => by simp [extend_eq_zero _ _ hz]

private lemma ext_mul :
    extend H (f * g) = extend H f * extend H g :=
  extend_eq H (fun _ => by simp) fun _ hz => by simp [extend_eq_zero _ _ hz]

private lemma ext_conj :
    extend H (fun z => conj (f z)) = fun z => conj (extend H f z) :=
  extend_eq H (fun _ => by simp) fun _ hz => by simp [extend_eq_zero _ _ hz]

end Extend

variable [MeasurableSpace K] [BorelSpace K]

section Measure

lemma subMeasure_apply (μ : Measure (TimeGroup K)) (s : Set (TimeGroup H)) :
    subMeasure H μ s = H.index * μ (incl H '' s) := by
  rw [subMeasure, Measure.smul_apply, (measurableEmbedding_incl H).comap_apply, nsmul_eq_mul]

lemma subMeasure_finite {μ : Measure (TimeGroup K)} (h : FiniteOffOne μ) :
    FiniteOffOne (subMeasure H μ) where
  zero := by
    rw [subMeasure_apply, image_singleton, map_one, h.zero, mul_zero]
  lt_top {s} hs hne := by
    rw [subMeasure_apply]
    refine ENNReal.mul_lt_top (by simp) (h.lt_top (hs.image (map_continuous _)) ?_)
    rintro ⟨x, hx, he⟩
    have := (isOpenEmbedding_incl H).injective (he.trans (map_one _).symm)
    exact hne (this ▸ hx)

private lemma sub_symmetry {μ : Measure (TimeGroup K)}
    {f : TimeGroup H → TimeGroup H} {g : TimeGroup K → TimeGroup K}
    (hf : Measurable f) (hs : Function.Surjective f)
    (hg : Measurable g) (hi : Function.Injective g)
    (he : ∀ x, g (incl H x) = incl H (f x))
    (hm : μ.map g = μ) : (subMeasure H μ).map f = subMeasure H μ := by
  ext s hms
  rw [Measure.map_apply hf hms, subMeasure_apply, subMeasure_apply]
  have e : incl H '' (f ⁻¹' s) = g ⁻¹' (incl H '' s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, (he x).symm⟩
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨x, rfl⟩ := hs x
      exact ⟨x, hx, hi ((he x).trans hxy)⟩
  rw [e, ← Measure.map_apply hg ((measurableEmbedding_incl H).measurableSet_image' hms), hm]

end Measure

variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [Wave K]

theorem Basic.sub (h : Basic (L K) (omega K)) :
    Basic (Lsub H) (omegaSub H) where
  add hf hg := by
    rw [Lsub, Lsub, Lsub, ext_add, h.add hf.extend hg.extend, mul_add]
  smul c _ hf := by
    rw [Lsub, Lsub, ext_smul, h.smul c hf.extend, mul_smul_comm]
  real hf := by
    rw [Lsub, Lsub, ext_conj, h.real hf.extend, map_mul, map_natCast]
  central a _ hf := by
    rw [Lsub, Lsub, ext_central, h.central _ hf.extend]
  inversion hf := by
    rw [Lsub, Lsub, ext_inv, h.inversion hf.extend]
  finite := subMeasure_finite _ h.finite
  map_inv := by
    rw [mapOrZero_eq_map continuous_inv.measurable.aemeasurable]
    exact sub_symmetry H continuous_inv.measurable inv_surjective
      continuous_inv.measurable inv_injective (fun _ => (_root_.map_inv _ _).symm) h.map_inv_eq
  map_conj a := by
    rw [mapOrZero_eq_map (by fun_prop)]
    refine sub_symmetry H ?_ ?_ ?_ ?_ ?_ (h.map_conj_eq (incl H a))
    · exact ((continuous_const.mul continuous_id').mul continuous_const).measurable
    · exact fun y => ⟨a⁻¹ * (y * a), by simp⟩
    · exact ((continuous_const.mul continuous_id').mul continuous_const).measurable
    · intro _ _ e
      exact mul_left_cancel (mul_right_cancel e)
    · intro
      simp
  eq_integral hf ho := by
    rw [Lsub, omegaSub, integral_subMeasure, h.eq_integral hf.extend, nsmul_eq_mul]
    rw [← tsupport_ext H, mem_preimage, map_one] at ho
    exact ho
  integrable hf he h₀ :=
    integrable_subMeasure H (h.integrable hf.extend (ext_even H he) (by simpa))
  integrable_prod hf hg hf₀ hg₀ := by
    apply integrable_subMeasure
    rw [ext_mul]
    exact h.integrable_prod hf.extend hg.extend (by simpa) (by simpa)
  eq_integral_prod {f g k} hf hg hk hf₀ hg₀ hk₀ := by
    change _ = ∫ z, (f * g * k) z ∂omegaSub H
    rw [Lsub, omegaSub, integral_subMeasure, ext_mul, ext_mul,
      h.eq_integral_prod hf.extend hg.extend hk.extend (by simpa) (by simpa) (by simpa),
      nsmul_eq_mul]
    rfl

theorem NoDiffusion.sub [NoDiffusion K] : HasNoDiffusion (Lsub H) (omegaSub H) := by
  intro f hf he h₀
  rw [Lsub, omegaSub, integral_subMeasure,
    NoDiffusion.law hf.extend (ext_even H he) (by simpa), nsmul_eq_mul]

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
