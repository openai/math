module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.After
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelTests.KernelExtension
public import OAI.NumberTheory.Langlands.BetaDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResidualInversion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarPair
import OAI.NumberTheory.Langlands.InvertsTest
import OAI.NumberTheory.Langlands.Beta

/-!
# Log-time coordinate for kernel tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

variable (s : Corona L) {F G : Score L}


open ProbabilityTheory

lemma echo_scalar {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hp : ∀ x ≤ 0, f x = 0) :
    s.echoAt .scalar f = ∫ x, f x ∂betaMeasure s.S := by
  have a := s.scalar.represents f hf hc
  have v := scalarResidual_variation s.sparse
  have b := (inversion_of_variation v.sparse v.measurable v.bound v.eq (inverts_test hf hc)).2
  have e : (∫ x, f (-x) ∂betaMeasure s.S) = 0 :=
    integral_eq_zero_of_ae ((betaMeasure_ae_pos s.S).mono fun x hx ↦ hp _ (by linarith))
  simp [hp 0 le_rfl,e] at b
  rw [b] at a
  change timeKernel s.S 1 1 f - _ / _ = _
  apply (mul_right_inj' (show (2:ℂ)*π ≠ 0 by simp [Real.pi_ne_zero])).mp
  rw [mul_sub, ← a]
  field_simp
  ring

def brown (x : ℝ) (z : ℂ) : ℂ := (max x 0 : ℝ) * z

def skin (f : ℝ → ℂ) (x : ℝ) := brown x (f (Real.log x))

lemma skin_zero (f : ℝ → ℂ) (x : ℝ) (hx : x ≤ 0) : skin f x = 0 := by
  simp [skin,brown,hx]

lemma skin_test {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    ContDiff ℝ (⊤ : ℕ∞) (skin f) ∧ HasCompactSupport (skin f) := by
  let K := Real.exp '' tsupport f
  have k : IsCompact K := hc.image Real.continuous_exp
  have zero x (hx : x ∉ K) : skin f x = 0 := by
    rcases le_or_gt x 0 with h | h
    · exact skin_zero f x h
    have : Real.log x ∉ tsupport f := fun e => hx ⟨_,e,Real.exp_log h⟩
    simp [skin,brown,image_eq_zero_of_notMem_tsupport this]
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, .of_support_subset_isCompact k
    (fun x hx => by_contra fun e => hx (zero x e))⟩
  by_cases hx : x ∈ K
  · have xp : 0 < x := by obtain ⟨_,_,rfl⟩ := hx; positivity
    apply ContDiffAt.congr_of_eventuallyEq (f := fun y => y * f (Real.log y))
    · exact Complex.ofRealCLM.contDiff.contDiffAt.mul
        (hf.contDiffAt.comp _ (Real.contDiffAt_log.mpr xp.ne'))
    · filter_upwards [Ioi_mem_nhds xp] with y (hy : 0 < y)
      rw [skin,brown,max_eq_left hy.le]
  · apply ContDiffAt.congr_of_eventuallyEq (f := fun _ => 0) contDiffAt_const
    filter_upwards [k.isClosed.isOpen_compl.mem_nhds hx] with y hy using zero y hy

def emulsion :=
  (weightMeasure (betaMeasure s.S) abs).map Real.log

instance : IsFiniteMeasure s.emulsion := by
  have : IsFiniteMeasure (weightMeasure (betaMeasure s.S) abs) := by
    apply (integrable_const_iff_isFiniteMeasure (show (1:ℝ) ≠ 0 by simp)).mp
    rw [integrable_weightMeasure (by fun_prop) abs_nonneg]
    simpa using s.sparse.integrable_beta_id.abs
  unfold emulsion
  infer_instance

lemma skin_integral {f : ℝ → ℂ} (hf : Measurable f) :
    (∫ x, f x ∂s.emulsion) = ∫ x, skin f x ∂betaMeasure s.S := by
  rw [emulsion,integral_map Real.measurable_log.aemeasurable hf.aestronglyMeasurable,
    integral_weightMeasure (by fun_prop) abs_nonneg]
  apply integral_congr_ae
  filter_upwards [betaMeasure_ae_pos s.S] with x hx
  rw [abs_of_pos hx,skin,brown,max_eq_left hx.le,Complex.real_smul]

variable (k : Flash L)

def Sepia (f : ℝ × L.G → ℂ) (z : ℂ) : Prop :=
  Continuous f ∧ HasCompactSupport f ∧ ∃ G, s.After k G z ∧
    ∀ p, G p = brown p.1.toAdd (f (Real.log p.1.toAdd, p.2))

lemma compact_sep {f : ℝ → ℂ} (hc : HasCompactSupport f) (g : L.G → ℂ) :
    HasCompactSupport (fun z : ℝ × L.G => f z.1 * g z.2) :=
  .of_support_subset_isCompact (hc.prod isCompact_univ)
    fun _ h => ⟨subset_closure (show f _ ≠ 0 from left_ne_zero_of_mul h), mem_univ _⟩

lemma sepia_tests : KernelTests s.emulsion (s.Sepia k) where
  regular h := ⟨h.1,h.2.1⟩
  add := by
    rintro f u g v ⟨c,b,F,a,e⟩ ⟨d,r,G,q,E⟩
    exact ⟨c.add d,b.add r,_,a.add q,fun p => by simp [e,E,brown,mul_add]⟩
  smul c := by
    rintro f u ⟨d,b,F,a,e⟩
    exact ⟨continuous_const.smul d, b.smul_left, _, a.smul _, fun p => by
      simp [e,brown,mul_left_comm]⟩
  positive := by
    rintro f _ ⟨_,_,G,a,e⟩ nn
    apply a.positive
    · intro x
      rw [e,brown,Complex.re_ofReal_mul]
      exact mul_nonneg (le_max_right ..) (nn _)
    · intro x h
      rw [e,brown,max_eq_right h]
      simp
  scalar {f} hf hc := by
    obtain ⟨ha,hb⟩ := skin_test hf hc
    let u := Pulse.mk _ (.of_continuous ha.continuous hb)
    rw [s.skin_integral hf.continuous.measurable, ← s.echo_scalar ha hb (skin_zero _)]
    refine ⟨hf.continuous.comp continuous_fst,
      by simpa using compact_sep hc (fun _ : L.G => 1),
      chord u Mode.scalar.e, ?_, ?_⟩
    · have e := s.after_chord k (u := u) ha .scalar
      simp [Mode.peak] at e
      exact e
    · intro p; rw [chord_apply]
      exact mul_one _

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
