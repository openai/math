module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.ToSt
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.Product
import OAI.NumberTheory.Langlands.ED.Scalar.GenericTarget
import OAI.NumberTheory.Langlands.ED.Scalar.Space
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor

/-! # Obtaining the map to stable vectors -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine

open Shadow ED Forms ArithmeticIntersections

lemma tensor_finite (R : Arith) : TensorFinite R := by
  intro P Q T i L L' M M' h k
  obtain ⟨_,hl⟩ := Arith.Form.exists_glb_of_edist_lt h
  obtain ⟨_,hm⟩ := Arith.Form.exists_glb_of_edist_lt k
  rw [Arith.Form.edist_reframe]
  exact Arith.Form.edist_lt_of_common_lower
    (Arith.Form.tensor_mono (hl.1 (by simp)) (hm.1 (by simp)))
    (Arith.Form.tensor_mono (hl.1 (by simp)) (hm.1 (by simp)))

variable [Division] [PencilExtension.{0}] {R : Arith} {s : Scalar R}

lemma polarizes (hs : s.Valid) : Polarizes s := by
  intro _ _ D hd x y
  rw [hd.gram_add_left hs,hd.gram_add_right hs,hd.gram_add_right hs,
    ← hd.conj_gram hs x y]
  simp only [Complex.add_re,Complex.conj_re]
  ring

variable [Division.Laws]

lemma crossLaw (hs : s.Valid) : CrossLaw s where
  box h h' := ⟨h.cross hs h', h.product_cross hs h'⟩
  effective := hs.effective_generic
  preserves := s.preserves_gen

variable [R.Coherent] [Framed.FlatProductLaw]
variable {G : Ground} {A : Arena G} {k : Type} [Field k] [Algebra K0 k]
variable [Points k] [Points.FramesAPI k]
variable {W : Wires A k} [W.Laws] {e : W.Engine R}
variable {P : Pool W.Live} {M : Model k P} {F : W.Frame M} {m : Meter k M.R}

public theorem obtain_toSt (hs : s.Valid) (he : e.Valid) (ht : e.Tensorial)
    (ho : e.Over s) (hc : e.Calibrated s)
    (hr : ∀ X, 0 < W.size X → (W.meter X).Regular)
    (hw : F.WireStable m) :
    e.HasToSt s F m :=
  mixable_hasToSt hs.isHeight hc (polarizes hs)
    (mixable (tensor_finite R) (crossLaw hs) hr he ht ho) hw

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine
