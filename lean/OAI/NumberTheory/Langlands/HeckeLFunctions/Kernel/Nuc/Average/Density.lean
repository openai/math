module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Core
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Basic
import OAI.NumberTheory.Langlands.CylExtend
import OAI.NumberTheory.Langlands.Schatten.Limits
import OAI.NumberTheory.Langlands.HilbRep.Basic

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open TimeGroup _root_.MeasureTheory Set Filter Topology Schatten
open scoped ContDiff NNReal ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  {V : HilbRep (TimeGroup K)}
  {f g : TimeGroup K → ℂ}
  {A : (TimeGroup K → ℂ) → V →L[ℂ] V}
  {T : ℝ}

/-! Smooth density for the graph trace norm, independent of spectral decomposition.
Approximate the operator by right composition with smooth test operators (which
avoids any need for smoothing properties of convolution on Lie quotients).
-/

namespace Average

section

omit [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

private def post (B : TC ℂ V V) (z : TimeGroup K) : TC ℂ V V :=
  TC.postcomp _ _ _ _ (V.ρ z⁻¹) B

private def pre (B : TC ℂ V V) (z : TimeGroup K) : TC ℂ V V :=
  TC.precomp _ _ _ _ (V.ρ z⁻¹) B

private lemma cont_post (h : V.Unitary) (B : TC ℂ V V) : Continuous (post B) :=
  continuous_iff_continuousAt.mpr fun _ =>
    TC.tendsto_postcomp ⟨1,Eventually.of_forall fun _ => h.opNorm_le _⟩
      (fun x => ((V.continuous_ρ x).comp continuous_inv).continuousAt) tendsto_const_nhds

omit [IsTopologicalGroup K] in
private lemma cont_pre (h : V.Unitary) (B : TC ℂ V V) : Continuous (pre B) := by
  refine continuous_iff_continuousAt.mpr fun z =>
    TC.tendsto_precomp ⟨1,Eventually.of_forall fun _ => h.opNorm_le _⟩
      ?_ tendsto_const_nhds
  have H (w : TimeGroup K) : (V.ρ w⁻¹).adjoint = V.ρ w :=
    (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (h.inner_left w) |>.symm
  simp only [H]
  exact fun x => (V.continuous_ρ x).continuousAt

end


variable (h : Average V A)

private def smoothOps (h : Average V A) (T : ℝ) : Submodule ℂ (TC ℂ V V) where
  carrier := {B | ∃ g, CylTest g ∧ Box T g ∧ A g = B.val}
  zero_mem' := ⟨0,cylTest_zero,Box.zero K T,h.zero⟩
  add_mem' := by
    rintro B C ⟨f,hf,hT,r⟩ ⟨g,hg,hU,s⟩
    exact ⟨_,hf.add hg,hT.add hU,
      by rw [h.add (test_of_cyl hf) (test_of_cyl hg), r,s,StrongerNorm.Space.val_add]⟩
  smul_mem' := by
    rintro c B ⟨f,hf,hT,r⟩
    exact ⟨_,hf.const_smul c,hT.smul c,
      by rw [h.smul (test_of_cyl hf),r,StrongerNorm.Space.val_smul]⟩

section
omit [T2Space K] [SecondCountableTopology K]

private lemma int_aux (hf : Test f) {L : TimeGroup K → TC ℂ V V} (hL : Continuous L) :
    Integrable (fun z => f z • L z) (kappa K) :=
  (hf.cont.smul hL).integrable_of_hasCompactSupport hf.supp.smul_right



private lemma apply_val {F : TimeGroup K → TC ℂ V V} (hF : Integrable F (kappa K)) (x : V) :
    (∫ z, F z ∂kappa K).val x = ∫ z, (F z).val x ∂kappa K :=
  (((ContinuousLinearMap.apply ℂ V x).comp (TC.valL ℂ V V)).integral_comp_comm hF).symm

include h

private lemma slide (hf : Test f) (hg : Test g) (B C : TC ℂ V V)
    (hb : B.val = A f) (hc : C.val = A g) :
    (∫ z, g z • pre B z ∂kappa K) = ∫ z, f z • post C z ∂kappa K := by
  ext x
  rw [apply_val (int_aux hg (cont_pre h.unitary _)),apply_val (int_aux hf (cont_post h.unitary _))]
  simp only [pre,post,StrongerNorm.Space.val_smul,smul_apply,TC.val_precomp,TC.val_postcomp,
    hb,hc,ContinuousLinearMap.comp_apply]
  rw [← h.eval hf, h.eval hg, ← (A f).integral_comp_comm (hg.integrand V _)]
  simp only [map_smul]

end

private lemma detect {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {u : TimeGroup K → E} (hu : Continuous u) (L : E →L[ℝ] ℝ)
    (hI : ∀ g : TimeGroup K → ℂ, CylTest g → Box 1 g →
      L (∫ z, g z • u z ∂kappa K) = 0) :
    L (u 1) ≤ 0 := by
  by_contra! hh
  let U := {z : TimeGroup K | 0 < L (u z) ∧ |z.1.toAdd| < 1}
  have ho : IsOpen U := by
    change IsOpen ({z | 0 < L (u z)} ∩ {z | |z.1.toAdd| < 1})
    exact (isOpen_lt continuous_const (L.continuous.comp hu)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hU : U ∈ 𝓝ˢ ({1} : Set (TimeGroup K)) := by
    rw [nhdsSet_singleton]
    exact ho.mem_nhds ⟨hh,by simp⟩
  obtain ⟨g,hg,hgu,hg0,hg1⟩ := exists_cylTest_bump isCompact_singleton hU
  have H (z) (hz : g z ≠ 0) := hgu (subset_tsupport _ hz)
  specialize hI (fun z => (g z : ℂ)) (hg.clm Complex.ofRealCLM) (by
    intro z hz
    rw [Complex.ofReal_eq_zero]
    exact not_ne_iff.mp fun h => hz.asymm (H z h).2)

  have hi : Integrable (fun z => g z • u z) (kappa K) :=
    (hg.continuous.smul hu).integrable_of_hasCompactSupport hg.2.smul_right
  simp only [Complex.coe_smul] at hI
  rw [← L.integral_comp_comm hi] at hI
  refine (integral_pos_of_integrable_nonneg_nonzero
    (L.continuous.comp (hg.continuous.smul hu)) (L.integrable_comp hi)
    ?_ (x := 1) ?_).ne' hI
  · intro z
    change 0 ≤ L (g z • u z)
    rw [map_smul,smul_eq_mul]
    by_cases h : g z = 0
    · simp [h]
    · exact mul_nonneg (hg0 z).1 (H z h).1.le
  · rw [nhdsSet_singleton] at hg1
    change L (g 1 • u 1) ≠ 0
    rw [hg1.self_of_nhds,Pi.one_apply,one_smul]
    exact hh.ne'

private lemma mem_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : Submodule ℂ E) (x : E)
    (h : ∀ L : E →L[ℝ] ℝ, (∀ y ∈ p, L y = 0) → L x ≤ 0) :
    x ∈ p.topologicalClosure := by
  let q := p.topologicalClosure.restrictScalars ℝ
  have : IsClosed (q : Set E) := p.isClosed_topologicalClosure
  obtain ⟨L,-,hL⟩ := exists_dual_vector'' ℝ (q.mkQL x)
  specialize h (L.comp q.mkQL) (by
    intro y hy
    have : q.mkQL y = 0 :=
      (Submodule.Quotient.mk_eq_zero q).mpr (p.le_topologicalClosure hy)
    simp only [ContinuousLinearMap.comp_apply,this,map_zero])

  rw [ContinuousLinearMap.comp_apply,hL] at h
  have hqx : q.mkQL x = 0 := norm_le_zero_iff.mp h
  exact (Submodule.Quotient.mk_eq_zero q).mp hqx

private lemma mem (hf : Test f) (hT : Box T f) (B : TC ℂ V V) (hb : B.val = A f) :
    B ∈ (smoothOps h (T+1)).topologicalClosure := by
  refine mem_aux _ _ fun L hL => ?_
  have h1 : pre B 1 = B := by
    ext; simp [pre]
  rw [← h1]
  refine detect (cont_pre h.unitary B) L fun g hg hg1 => ?_
  let C := (h.traceClass hg).toTC
  rw [slide h hf (test_of_cyl hg) B C hb rfl,
    ← L.integral_comp_comm (int_aux hf (cont_post h.unitary C))]
  refine (integral_congr_ae (g := fun _ => 0) (Eventually.of_forall fun z => ?_)).trans
    (integral_zero _ _)
  apply hL
  by_cases hz : T < |z.1.toAdd|
  · rw [hT z hz,zero_smul]
    exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ⟨_,hg.comp_mul_right z⁻¹, ?_, ?_⟩
  · intro y hy
    apply hg1
    change 1 < |y.1.toAdd - z.1.toAdd|
    linarith [abs_sub_abs_le_abs_sub y.1.toAdd z.1.toAdd]
  · rw [h.right (test_of_cyl hg),post,TC.val_postcomp]
    rfl


include h

lemma density (hf : Test f) (hT : Box T f) (ht : IsTraceClass (A f)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g, CylTest g ∧ Box (T+1) g ∧ tc V A (f-g) < ε := by
  let B := ht.toTC
  have hb : B.val = A f := rfl
  obtain ⟨C,hC,hε⟩ := EMetric.mem_closure_iff.mp (mem h hf hT B hb) ε hε
  obtain ⟨g,hg,hgT,hc⟩ := hC
  refine ⟨g,hg,hgT,?_⟩
  rw [tc,h.sub hf (test_of_cyl hg),hc,← hb,← StrongerNorm.Space.val_sub,
    TC.eTraceNorm_val,← edist_eq_enorm_sub]
  exact hε

end Average


end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
