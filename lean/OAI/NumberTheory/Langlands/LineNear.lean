module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormRealize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure

/-! Line tests for forms at finite distance -/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith

variable {C : Ac.{0}} {R S : Arith} {ι : Type} {X : C}

@[simp] theorem AF.bipForm_wire (F : AF C R.B) (X Y : C) :
    F.bipForm (F.bundle X).form (F.bundle Y).form = (F.bundle (bip X Y)).form := by
  rw [bipForm, Form.reframe_eq_iff_reframe_symm, IsoA.symm_symm]
  exact (BipForms.of F).reframe_bipIso X Y

namespace ArithmeticIntersections.Arith

theorem LineExpr.edist_lt (F : AF C R.B) {l : ι → R.UnitForm}
    (hl : ∀ i, edist (l i) 0 < ⊤) (e : LineExpr ι X) :
    edist (e.eval F l) (F.bundle X).form < ⊤ := by
  induction e with
  | wire => simp [eval]
  | @shift X i e ih =>
    obtain ⟨k,hk⟩ := Form.exists_glb_of_edist_lt (hl i)
    obtain ⟨L,hL⟩ := Form.exists_glb_of_edist_lt ih
    rw [eval]
    refine Form.edist_lt_of_common_lower (K := k +ᵥ L)
      (Form.vadd_mono (hk.1 (by simp)) (hL.1 (by simp))) ?_
    rw [← zero_vadd R.UnitForm (F.bundle X).form]
    exact Form.vadd_mono (hk.1 (by simp)) (hL.1 (by simp))
  | bip _ _ ih ih' =>
    rw [eval, ← AF.bipForm_wire, AF.bipForm, AF.bipForm,
      Form.edist_reframe, Form.edist_bip]
    exact ENNReal.add_lt_top.mpr ⟨ih, ih'⟩

theorem BasedMap.cutExact_of_near [Tensor C] {F : TFun C R.B} {G : TFun C S.B}
    (m : BasedMap F G) {l : ι → R.UnitForm} (hg : F.ExprGenerates l)
    (hl : ∀ i, edist (l i) 0 < ⊤)
    (h : ∀ ⦃X⦄ (p : (F.bundle X).Cut),
      (G.bundle X).d (m.cut p) = (F.bundle X).d p) :
    m.CutExact := by
  refine m.cutExact_of_reflects (m.reflectsRat_of_expr hg fun X e p => ?_)
  have he := e.edist_lt F.toAF hl
  have hm : Monotone (m.sendForm (X := X)) := fun _ _ hk =>
    Form.reframe_mono (m.form_mono hk) _
  have he' : edist (m.sendForm (e.eval F.toAF l)) (G.bundle X).form < ⊤ := by
    rw [← m.sendForm_wire]
    obtain ⟨_,hk⟩ := Form.exists_glb_of_edist_lt he
    exact Form.edist_lt_of_common_lower (hm (hk.1 (by simp))) (hm (hk.1 (by simp)))
  rw [Form.rational_iff_of_edist_lt he', Form.rational_iff_of_edist_lt he,
    ← Form.d_ne_bot, ← Form.d_ne_bot, Bundle.d_form, Bundle.d_form, h]
  exact id

end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands
