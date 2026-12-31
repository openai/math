module

public import OAI.NumberTheory.Langlands.Harmonic.Slice
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Profile
public import OAI.NumberTheory.Langlands.Harmonic.Field
public import OAI.NumberTheory.Langlands.FlowLaws
import OAI.NumberTheory.Langlands.Harmonic.ScalarGraph
import OAI.NumberTheory.Langlands.Schatten.TCIdeal
import OAI.NumberTheory.Langlands.TimeGroupIndex
import OAI.NumberTheory.Langlands.SubMeasure

/-!
# Action of the graph profile

Paper 3 kern:coefficient: action matches the flow.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Langlands

open Langlands.HeckeLFunctions.Kernel Langlands.PTensor _root_.MeasureTheory Langlands.TimeGroup Langlands.HilbRep
open CompactlySupported
open scoped _root_.TensorProduct

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [T2Space K]
  {H : Harmonic K}
  {B : OpenSubgroup K} {E : HilbRep (TimeGroup B)} [FiniteDimensional ℂ E]
  {h : C_c(ℝ, ℂ)}
  {w : H.RE (EndC E) 2}

omit [T2Space K] in
private lemma restrict_integral (f : TimeGroup K → H.unary)
    (hs : ∀ z, z.2 ∉ B → f z = 0) :
    (B.index : ℂ) • (∫ z, f z ∂kappa K) = ∫ z, f (incl B z) ∂kappa B := by
  have e : TimeGroup.extend B (fun z => f (incl B z)) = f := by
    funext z
    by_cases hz : z ∈ Set.range (incl B)
    · obtain ⟨z,rfl⟩ := hz
      rw [extend_incl]
    · rw [mem_range_incl] at hz
      exact (extend_eq_zero _ _ hz).trans (hs z hz).symm
  rw [← subMeasure_kappa B, integral_subMeasure, e, Nat.cast_smul_eq_nsmul]

variable (h) in
private lemma average_entry
    (l : StrongDual ℂ E) (a : E) (d : Fin 3) (x : H.grade d) :
    (B.index : ℂ) • H.average (sliced (profile E h) (l.comp (feed E a))) (H.gradeIn d x) =
      leftSlice l (H.feedIn E d
        ((H.coeff d B E).timeAverage (fun z => pulse h z.1.toAdd) (x ⊗ₜ[ℂ] a))) := by
  have hc : Continuous (fun z : TimeGroup B => pulse h z.1.toAdd) :=
    (continuous_pulse h.continuous).comp continuous_fst.toAdd
  rw [average_apply, restrict_integral]
  · rw [HilbRep.timeAverage_apply _ hc (hasCompactSupport_test _ _),
      ← ContinuousLinearMap.comp_apply (leftSlice l),
      ← ContinuousLinearMap.integral_comp_comm]
    · congr 1
      funext z
      rw [sliced_apply, profile_incl,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        map_smul (H.feedIn E d), map_smul (leftSlice l),
        ← H.shiftE_feedIn, feedIn_tmul, shiftE, pullRE, map_tmul, leftSlice_tmul,
        Arena.SHom.L_coe, pullR_shift]
      simp [feed, smul_smul]
    · exact (H.coeff d B E).integrable_timeAverage hc (hasCompactSupport_test _ _) _
  · intro z hz
    rw [sliced_apply, profile_out E h _ hz, map_zero, zero_smul]

section

variable [Nontrivial H]

private lemma act_profile_feed
    (hw : H.KernelGraphE (sliced (profile E h)) w)
    (d) (t : H.coeff d B E) :
    H.actE E B.index w (H.feedIn E d t) =
      H.feedIn E d ((H.coeff d B E).timeAverage (fun z => pulse h z.1.toAdd) t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ h k => simp [h,k]
  | tmul x a =>
    rw [feedIn_tmul]
    apply PTensor.leftSlice_ext
    intro l
    rw [hw.slice_act, average_entry]

lemma KernelGraphE.act_flow
    (hw : H.KernelGraphE (sliced (profile E h)) w) (d x) :
    H.actE E B.index w (H.flowIn E d x) =
      H.flowIn E d ((H.flow d B E).integrate h x) := by
  rw [flowIn_eq, flowIn_eq, act_profile_feed hw,
    timeAverage_pulse _ (h := ⇑h) h.continuous h.hasCompactSupport,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, fieldProj_coe]
  rfl

theorem KernelGraphE.operator
    (hw : H.KernelGraphE (sliced (profile E h)) w) (d) :
    (H.fieldChart E B.index).op w d = (H.flow d B E).integrate h := by
  have hu : (H.flowOut E d).comp
      ((H.actE E B.index w).comp (H.flowIn E d)) = (H.flow d B E).integrate h := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hw.act_flow, flowOut_in]
  exact hu

theorem KernelGraphE.trace_formula
    (hw : H.KernelGraphE (sliced (profile E h)) w)
    (hi : w ∈ H.invar (roll B) (atEnds E 0 1)) :
    (∀ d, Schatten.IsTraceClass ((H.flow d B E).integrate h)) ∧
    H.supertrace B E h = H.diagE E B.index w := by
  have hp : B.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hn : (B.index : ℂ) ≠ 0 := by exact_mod_cast hp
  have hd := H.field_diagonal E B.index hn
  have hv : (H.fieldChart E B.index).Valid w := by
    rw [field_valid, mem_invarPiece]
    exact ⟨hw.homog, hi⟩
  refine ⟨fun d => ?_, ?_⟩
  · rw [← hw.operator d]
    exact hd.traceClass hv d
  · change _ = (H.fieldChart E B.index).diag w
    rw [hd.diag hv, Fin.sum_univ_three, supertrace, hw.operator 0, hw.operator 1, hw.operator 2]
    norm_num [sub_eq_add_neg]

end

open Langlands.Schatten

private lemma tc_entry (d) (ht : IsTraceClass ((H.flow d B E).integrate h))
    (l : StrongDual ℂ E) (a : E) :
    IsTraceClass (H.graphAverage (sliced (profile E h) (l.comp (feed E a))) d) := by
  have hn : (B.index : ℂ) ≠ 0 := by
    exact_mod_cast Subgroup.FiniteIndex.index_ne_zero (H := B.toSubgroup)
  let p : H.grade d →L[ℂ] H.flow d B E :=
    (H.coeff d B E).fieldProj ∘L (TensorProduct.mkHilb ℂ _ _).flip a
  let q : H.flow d B E →L[ℂ] H.grade d :=
    H.gradeOut d ∘L leftSlice l ∘L H.flowIn E d
  have e : (B.index : ℂ) • H.graphAverage (sliced (profile E h) (l.comp (feed E a))) d =
      q ∘L (H.flow d B E).integrate h ∘L p := by
    apply ContinuousLinearMap.ext
    intro x
    refine (H.gradeOut_in d _).symm.trans ?_
    rw [smul_apply, map_smul, gradeIn_graphAverage,
      average_entry, timeAverage_pulse _ (h := ⇑h) h.continuous h.hasCompactSupport]
    rfl
  rw [← inv_smul_smul₀ hn (H.graphAverage _ _), e]
  exact ((ht.comp p).comp_left q).smul _

theorem kernel_of_grade_one (t : H.MixedTrace)
    (ht : IsTraceClass ((H.flow 1 B E).integrate h)) :
    ∃ w, H.KernelGraphE (sliced (profile E h)) w := by
  rw [H.exists_kernelGraphE_iff t]
  intro L
  let b := Module.finBasis ℂ E
  let l := fun i => L.comp (outer E (PTensor.coeff b i))
  have e : L = ∑ i, (l i).comp (feed E (b i)) := by
    apply ContinuousLinearMap.ext
    intro A
    simp only [sum_apply, ContinuousLinearMap.comp_apply, l, ← map_sum]
    congr 1
    ext x
    symm
    simpa [feed, outer, PTensor.coeff_apply, -Module.Basis.sum_repr] using
      congrArg A (b.sum_repr x)
  rw [e, map_sum, map_sum]
  apply IsTraceClass.sum
  intro i _
  exact H.graphAverage_one _ ▸ tc_entry 1 ht (l i) (b i)

end OAI.NumberTheory.Langlands.Harmonic
