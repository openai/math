module

public import OAI.NumberTheory.Langlands.MotionReg
public import OAI.NumberTheory.Langlands.UnlambdaLemmas
import OAI.NumberTheory.Langlands.PlacePt.PointRational
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Symmetric place contact and regularization rules -/

public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory TimeGroup

@[simp] lemma regCut_zero (p : Place ℚ) : regCut p 0 = 1 := by
  cases p <;> simp [regCut]

@[simp] lemma regCut_neg (p : Place ℚ) (t : ℝ) : regCut p (-t) = regCut p t := by
  cases p <;> simp [regCut]

@[fun_prop] lemma measurable_regCut (p : Place ℚ) : Measurable (regCut p) := by
  cases p
  · exact measurable_const.ite (measurableSet_singleton _) measurable_const
  · unfold regCut
    fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {G : Type*} [One G] (p : Place ℚ) (f : TimeGroup G → E)

@[simp] lemma regSub_one : regSub p f 1 = 0 := by simp [regSub]

lemma regSub_eq (h : f 1 = 0) : regSub p f = f := by
  ext; simp [regSub, h]

variable [MeasurableSpace G] {f}

lemma stronglyMeasurable_regSub (h : StronglyMeasurable f) :
    StronglyMeasurable (regSub p f) :=
  have ht : Measurable (fun z : TimeGroup G => z.1.toAdd) := measurable_fst
  h.sub (((measurable_regCut p).comp ht).stronglyMeasurable.smul stronglyMeasurable_const)

end

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

lemma GoodContact.unlambda_inv {D : Set (TimeGroup G)} {μ : Measure (TimeGroup G)}
    (h : GoodContact D μ) : (unlambda μ).map (·⁻¹) = unlambda μ := by
  apply lambda_injective
  have hm : Measurable (fun z : TimeGroup G => z⁻¹) := by fun_prop
  rw [lambda_unlambda, lambda, unlambda, GoodContact.withDensity_map _ hm (by fun_prop),
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  suffices e : (μ.withDensity (fun z => ENNReal.ofReal ((scale z)⁻¹))).map (·⁻¹) = μ by
    refine Eq.trans ?_ e
    congr 2
    funext z
    simp only [Pi.mul_apply, Function.comp_apply, scale]
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_neg]
    congr 2
    simp
  rw [← h.inv, Measure.map_map hm hm]
  simp

end

namespace PlacePt

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable (x : PlacePt K)

lemma finite_symContact : FiniteOffOne x.symContact :=
  x.good_contact.finite.unlambda

instance : SigmaFinite x.symContact :=
  x.finite_symContact.sigmaFinite

lemma ae_symContact : MeasureTheory.ae x.symContact = MeasureTheory.ae x.contact :=
  ae_unlambda _

lemma symContact_inv : x.symContact.map (·⁻¹) = x.symContact :=
  x.good_contact.unlambda_inv

@[simp] lemma lambda_symContact : lambda x.symContact = x.contact :=
  lambda_unlambda _

private lemma fst_conj {G : Type} [Group G] (a z : TimeGroup G) : (a * z * a⁻¹).1 = z.1 := by
  rw [Prod.fst_mul, Prod.fst_inv, Prod.fst_mul, mul_comm a.1, mul_inv_cancel_right]

lemma symContact_smul (a : TimeGroup K) :
    (a • x).symContact = x.symContact.map (fun z => a * z * a⁻¹) := by
  rw [symContact, symContact, contact_smul, unlambda,
    GoodContact.withDensity_map _ (by fun_prop) (by fun_prop)]
  simp_rw [Function.comp_def, fst_conj]
  rfl

variable (f g : TimeGroup K → E)

lemma reg_unsub (h : f 1 = 0) : x.reg f = ∫ z, f z ∂x.symContact := by
  simp [reg, h, regSub_eq _ _ h]

lemma reg_smul_pt (a : TimeGroup K) :
    (a • x).reg f = x.reg (fun z => f (a * z * a⁻¹)) := by
  have hm : MeasurableEmbedding (fun z => a * z * a⁻¹) :=
    ((Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)).measurableEmbedding
  rw [reg, reg, symContact_smul, rational_smul, hm.integral_map]
  simp only [regSub, mul_one, mul_inv_cancel, fst_conj]

lemma reg_inv : x.reg (fun z => f z⁻¹) = x.reg f := by
  have hm : MeasurableEmbedding (fun z : TimeGroup K => z⁻¹) :=
    (Homeomorph.inv _).measurableEmbedding
  symm
  rw [reg, ← x.symContact_inv, hm.integral_map, reg]
  simp [regSub]

@[simp] lemma reg_zero : x.reg (0 : TimeGroup K → E) = 0 := by
  rw [reg_unsub _ _ rfl]; simp

variable {f g}

lemma reg_add (h : Integrable (regSub x.rational f) x.symContact)
    (k : Integrable (regSub x.rational g) x.symContact) :
    x.reg (f + g) = x.reg f + x.reg g := by
  have e (z) : regSub x.rational (f + g) z = regSub x.rational f z + regSub x.rational g z := by
    simp only [regSub, Pi.add_apply, smul_add]
    abel
  rw [reg, reg, reg, Pi.add_apply, smul_add]
  simp_rw [e]
  rw [integral_add h k]
  abel

lemma reg_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F)
    (h : Integrable (regSub x.rational f) x.symContact) :
    x.reg (L ∘ f) = L (x.reg f) := by
  rw [reg, reg, map_add, map_smul, ← L.integral_comp_comm h]
  simp [regSub]

end PlacePt
end OAI.NumberTheory.Langlands
