module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Core
import OAI.NumberTheory.Langlands.Cyl

@[expose] public section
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

section

omit [Group K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

lemma Test.zero : Test (0 : TimeGroup K → ℂ) :=
  ⟨continuous_zero, HasCompactSupport.zero⟩

lemma Test.add (h : Test f) (h' : Test g) : Test (f+g) :=
  ⟨h.cont.add h'.cont, h.supp.add h'.supp⟩

lemma Test.sub (h : Test f) (h' : Test g) : Test (f-g) :=
  ⟨h.cont.sub h'.cont, h.supp.sub h'.supp⟩

lemma Test.mul (h : Test f) (hc : Continuous g) : Test (fun z => g z * f z) :=
  ⟨hc.mul h.cont, h.supp.mul_left⟩

lemma Test.smul (h : Test f) (c : ℂ) : Test (c • f) := h.mul continuous_const

lemma Test.box (h : Test f) : ∃ T, Box T f := by
  obtain ⟨T,hT⟩ := (h.supp.image (f := fun z => |z.1.toAdd|) (by fun_prop)).bddAbove
  exact ⟨T,fun z hz => image_eq_zero_of_notMem_tsupport
    (fun hm => hz.not_ge (hT (mem_image_of_mem _ hm)))⟩

variable {W U Q : Gauge K}

lemma Dom.trans (h : Dom W U) (h' : Dom U Q) : Dom W Q := by
  intro T
  obtain ⟨c,hc⟩ := h T
  obtain ⟨d,hd⟩ := h' T
  refine ⟨d * c, fun f hf hT => (hd _ hf hT).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr; exact hc _ hf hT


lemma Dom.of_le (h : ∀ f, Test f → Q f ≤ W f) : Dom W Q :=
  fun _ => ⟨1,fun f hf _ => by simpa using h f hf⟩

lemma Dom.add (h : Dom W U) (h' : Dom W Q) : Dom W (fun f => U f + Q f) := by
  intro T
  obtain ⟨c,hc⟩ := h T
  obtain ⟨d,hd⟩ := h' T
  refine ⟨c+d,fun f hf hT => ?_⟩
  rw [ENNReal.coe_add, add_mul]
  exact add_le_add (hc _ hf hT) (hd _ hf hT)

lemma Dom.lt_top (h : Dom W U) (hf : Test f) (hW : W f < ⊤) : U f < ⊤ := by
  obtain ⟨T,hT⟩ := hf.box
  obtain ⟨_,hc⟩ := h T
  exact (hc _ hf hT).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hW)

lemma Dom.zero (h : Dom W U) (hf : Test f) (hW : W f = 0) : U f = 0 := by
  obtain ⟨T,hT⟩ := hf.box
  obtain ⟨_,hc⟩ := h T
  simpa [hW] using hc _ hf hT

lemma Compare.symm (h : Compare W U) : Compare U W := ⟨h.2,h.1⟩

lemma Compare.trans (h : Compare W U) (h' : Compare U Q) : Compare W Q :=
  ⟨h.1.trans h'.1,h'.2.trans h.2⟩

lemma Compare.lt_top (h : Compare W U) (hf : Test f) : W f < ⊤ ↔ U f < ⊤ :=
  ⟨h.1.lt_top hf,h.2.lt_top hf⟩


omit [TopologicalSpace K]

lemma Box.zero (K : Type) (T) : Box T (0 : TimeGroup K → ℂ) := fun _ _ => rfl

lemma Box.mono {U : ℝ} (h : Box T f) (hu : T ≤ U) : Box U f :=
  fun z hz => h z (hu.trans_lt hz)

lemma Box.add (h : Box T f) (h' : Box T g) : Box T (f+g) :=
  fun z hz => by rw [Pi.add_apply, h z hz, h' z hz, add_zero]

lemma Box.sub (h : Box T f) (h' : Box T g) : Box T (f-g) :=
  fun z hz => by rw [Pi.sub_apply, h z hz, h' z hz, sub_zero]

lemma Box.mul (h : Box T f) (g : TimeGroup K → ℂ) : Box T (fun z => g z * f z) :=
  fun z hz => by simp only [h z hz,mul_zero]

lemma Box.smul (h : Box T f) (c : ℂ) : Box T (c • f) := h.mul fun _ => c

end

section
omit [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

omit [IsTopologicalGroup K] [CompactSpace K] in
lemma test_of_cyl (h : CylTest f) : Test f := ⟨h.continuous,h.2⟩

omit [CompactSpace K]

lemma Test.right (h : Test f) (z) : Test (fun y => f (y * z)) :=
  ⟨h.cont.comp (continuous_id.mul continuous_const),
   h.supp.comp_homeomorph (.mulRight z)⟩

end

omit [T2Space K] [SecondCountableTopology K]

lemma Test.int (h : Test f) : Integrable f (kappa K) :=
  h.cont.integrable_of_hasCompactSupport h.supp


lemma Test.integrand (h : Test f) (V : HilbRep (TimeGroup K)) (x : V) :
    Integrable (fun z => f z • V.ρ z⁻¹ x) (kappa K) :=
  (h.cont.smul ((V.continuous_ρ x).comp continuous_inv)).integrable_of_hasCompactSupport
    h.supp.smul_right

namespace Average

variable (h : Average V A)
include h

lemma zero : A 0 = 0 := by
  ext
  simp [h.eval Test.zero]

lemma add (hf : Test f) (hg : Test g) : A (f+g) = A f + A g := by
  ext x
  simp only [add_apply,h.eval hf,h.eval hg,h.eval (hf.add hg),
    Pi.add_apply,add_smul]
  exact integral_add (hf.integrand V _) (hg.integrand V _)

lemma sub (hf : Test f) (hg : Test g) : A (f-g) = A f - A g := by
  rw [eq_sub_iff_add_eq,← h.add (hf.sub hg) hg,sub_add_cancel]

lemma smul (hf : Test f) (c : ℂ) : A (c • f) = c • A f := by
  ext x
  simp only [smul_apply,h.eval hf,h.eval (hf.smul c),
    Pi.smul_apply,smul_eq_mul,mul_smul,integral_smul]


lemma right (hf : Test f) (z) :
    A (fun y => f (y * z)) = V.ρ z ∘L A f := by
  ext x
  rw [ContinuousLinearMap.comp_apply, h.eval (hf.right z), h.eval hf,
    ← (V.ρ z).integral_comp_comm (hf.integrand V _)]
  rw [← integral_mul_right_eq_self (fun y => V.ρ z (f y • V.ρ y⁻¹ x)) z]
  simp only [map_smul, ← mul_apply_eq_comp, ← map_mul,mul_inv_rev,mul_inv_cancel_left]

end Average


end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
