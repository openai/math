module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.LocalMeasure
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal

/-!
# Positive functional on local tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build


open Set Filter MeasureTheory Topology CompactlySupported
open scoped NNReal

private theorem linear (f : ℝ≥0 → ℝ≥0) (add : ∀ a b, f (a+b) = f a + f b) (a : ℝ≥0) :
    f a = a * f 1 := by
  have h0 : f 0 = 0 := by simpa using add 0 0
  let g : ℝ≥0 →+ ℝ≥0 := ⟨⟨f,h0⟩,add⟩
  have mono : Monotone g := by
    intro x y h
    obtain ⟨z,rfl⟩ := exists_add_of_le h
    rw [map_add]; exact le_self_add
  change g a = a * g 1
  apply NNReal.eq
  rw [NNReal.coe_mul]
  by_contra v
  have p := abs_pos.mpr (sub_ne_zero.mpr v)
  obtain ⟨n,hn⟩ := exists_nat_gt ((g 1:ℝ)/|(g a:ℝ) - a*(g 1:ℝ)|)
  let m := ⌊(n:ℝ≥0)*a⌋₊
  have lo : (m:ℝ≥0) ≤ n*a := Nat.floor_le zero_le
  have hi : n*a ≤ (m:ℝ≥0)+1 := (Nat.lt_floor_add_one _).le
  have fg (k : ℕ) (x) : g (k*x) = k*g x := by simpa using map_nsmul g k x
  have val : g m = m*g 1 := by simpa using fg m 1
  have l := mono lo
  have r := mono hi
  rw [fg,val] at l
  rw [fg,map_add,val] at r
  have ll := mul_le_mul_of_nonneg_right lo (zero_le : 0 ≤ g 1)
  have rr := mul_le_mul_of_nonneg_right hi (zero_le : 0 ≤ g 1)
  rw [← NNReal.coe_le_coe] at l r ll rr
  push_cast at l r ll rr
  rw [div_lt_iff₀ p, ← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← abs_mul] at hn
  exact (not_le_of_gt hn) (abs_le.mpr ⟨by linarith,by linarith⟩)

variable {X : Type} [TopologicalSpace X] {U : Set X}

open Classical in
private def extend (f : C_c(↥U, ℝ≥0)) (x : X) : ℝ :=
  if h : x ∈ U then f ⟨x,h⟩ else 0

private theorem extends_val (f : C_c(↥U, ℝ≥0)) (x : U) : extend f x = f x := by simp [extend]

private theorem extend_test [T2Space X] (o : IsOpen U) (f : C_c(↥U, ℝ≥0)) :
    NTest U (extend f) := by
  have k := f.hasCompactSupport.image continuous_subtype_val
  have s : ∀ x, extend f x ≠ 0 → x ∈ Subtype.val '' tsupport f := by
    intro x h
    unfold extend at h
    split at h
    · exact ⟨_,subset_tsupport f (by simpa using h),rfl⟩
    exact (h rfl).elim
  refine ⟨TestOn.of_compact ?_ k (by rintro _ ⟨x,-,rfl⟩; exact x.property) s, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases h : x ∈ Subtype.val '' tsupport f
    · have c : ContinuousOn (extend f) U := by
        rw [continuousOn_iff_continuous_domRestrict,
          show U.domRestrict (extend f) = fun x => (f x : ℝ) from funext (extends_val f)]
        exact f.continuous.subtype_val
      obtain ⟨x,-,rfl⟩ := h
      exact c.continuousAt (o.mem_nhds x.property)
    · exact continuousAt_const (y := (0:ℝ)) |>.congr
        (Eventually.mono (k.isClosed.isOpen_compl.mem_nhds h) (  fun x hx => (not_ne_iff.mp (mt (s x) hx)).symm))
  · intro x; unfold extend; split <;> simp

private theorem compact_pre {K : Set X} (k : IsCompact K) (s : K ⊆ U) :
    IsCompact ((Subtype.val : U → X) ⁻¹' K) := by
  rwa [IsEmbedding.subtypeVal.isCompact_iff,image_preimage_eq_inter_range,
    Subtype.range_val,inter_eq_self_of_subset_left s]

private theorem shrink [T2Space X] {f : X → ℝ} (h : NTest U f) :
    ∃ g : C_c(↥U, ℝ≥0), extend g = f := by
  let p : C(↥U, ℝ≥0) :=
    ⟨fun x => ⟨f x,h.nonneg _⟩,(h.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have k : HasCompactSupport p :=
    .of_support_subset_isCompact (compact_pre h.compact h.support)
      fun _ hx => subset_tsupport _ fun e => hx (NNReal.eq e)
  refine ⟨⟨p,k⟩,funext fun x => ?_⟩
  unfold extend
  split
  · rfl
  · exact (not_ne_iff.mp (mt h.mem ‹_›)).symm

/-- Local score measure representation. -/
theorem represent [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (o : IsOpen U) (T : ∀ f, NTest U f → ℝ)
    (pos : ∀ f h, 0 ≤ T f h)
    (add : ∀ f h g k, T (f+g) (NTest.add h k) = T f h + T g k) :
    ∃ μ, LocalOn U μ ∧ ∀ f h, T f h = ∫ x, f x ∂μ := by
  have := o.locallyCompactSpace
  let φ (f : C_c(↥U, ℝ≥0)) : ℝ≥0 := ⟨T _ (extend_test o f),pos _ _⟩
  have plus (f g) : φ (f+g) = φ f + φ g := by
    have h : extend (f+g) = extend f + extend g := by
      ext x; by_cases e : x ∈ U <;> simp [extend,e]
    apply NNReal.eq
    change T _ _ = T _ _ + T _ _
    rw [← add]
    congr
  let L : C_c(↥U, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 := {
    toFun := φ
    map_add' := plus
    map_smul' := by
      intro c f
      simpa using linear (fun x => φ (x • f)) (by intro x y; exact (congrArg φ (add_smul x y f)).trans (plus ..)) c }
  let μ := NNRealRMK.rieszMeasure L
  have e := MeasurableEmbedding.subtype_coe o.measurableSet
  refine ⟨μ.map Subtype.val,⟨?_,?_⟩,?_⟩
  · rw [e.map_apply]
    simp
  · intro K k s
    rw [e.map_apply]
    exact (compact_pre k s).measure_lt_top
  · intro f h
    obtain ⟨g,rfl⟩ := shrink h
    rw [e.integral_map]
    simp_rw [extends_val]
    exact (NNRealRMK.integral_rieszMeasure L g).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
