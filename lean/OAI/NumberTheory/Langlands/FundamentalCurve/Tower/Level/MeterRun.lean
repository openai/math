module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterLevel
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MapPole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FeesTotal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.TensorScalar
import OAI.NumberTheory.Langlands.BaseBasic

/-!
# Running Level engines
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

lemma finite_pole (X Y : R.Bundle) (f) : X.Rat Y f ↔ X.form.pole Y.form f < ⊤ := by
  rw [Form.pole_lt_top, Bundle.bip_form, Bundle.rational_form]
  rfl

lemma generic_scalar (X : R.Bundle) (a) :
    X.map X (tScalar a X.obj) = tScalar (R.ηT.mapUnit a) X.gen := by
  unfold Bundle.map
  erw [R.ηT.map_tScalar]
  rw [tScalar_nat, ← Mor.seq_assoc, X.iso.inv_hom,Mor.aid_seq]

lemma ng_scalar [R.NeutralTensor] (a) (X : R.NG) :
    R.ng.map (R.scalarNG a X) = tScalar (R.ηT.mapUnit (R.kEnd a)) (R.ng X) := by
  have h : R.nWeakT.map (tScalar (R.scalarsN a) X) = R.scalarNG a X :=
    R.nWeakT.map_tScalar _ _
  rw [← h]
  exact generic_scalar (R.ofNG X) _

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

lemma lift_scalar (X : B.R.NG) (a) :
    L.liftArrow (L.H.genericScalar L.scalarHom a (L.wire X).gen) = B.R.scalarNG a X := by
  unfold Arith.genericScalar
  rw [← generic_scalar]
  exact L.liftArrow_scalar X a

variable [ResolutionAPI false]

lemma pole_lift {X Y : B.R.NG} (f : Mor (L.wire X).gen (L.wire Y).gen) :
    (B.R.ofNG X).form.pole (B.R.ofNG Y).form (B.R.ng.map (L.liftArrow f)) =
      (L.wire X).form.pole (L.wire Y).form f := by
  by_cases hf : (L.wire X).Rat (L.wire Y) f
  · let m := (L.horiz false).realize
    have h := m.pole_arrow (ℓ := L.H.degLength) (t := B.R.degLength)
      (c := 1) zero_le_one (fun P _ => (m.deg_eq P).trans (one_mul _).symm)
      (X := X) (Y := Y) hf
    rw [degLength_pole,degLength_pole,ENNReal.ofReal_one,one_mul] at h
    exact h
  · have hk := (L.rat_liftArrow_iff f).not.mpr hf
    rw [finite_pole, not_lt, top_le_iff] at hk hf
    rw [hk,hf]

omit [B.R.NeutralTensor] [ResolutionAPI false] in
lemma ng_deg (X : B.R.NG) : B.R.deg (B.R.ofNG X).obj = 0 := (B.R.neutral_ofNG X).deg

lemma pole_ng {X Y : B.R.NG} (f : Mor X Y) (hf : L.WireRat f) :
    (B.R.ofNG X).form.pole (B.R.ofNG Y).form (B.R.ng.map f) =
      ENNReal.ofReal (B.arrowHeight f) := by
  have hk : (B.R.ofNG X).Rat (B.R.ofNG Y) (B.R.ng.map f) := by
    rw [← hf.lift_down,L.rat_liftArrow_iff]
    exact hf.down
  rw [← degLength_pole,B.R.degLength.pole_eq hk,TorsionLength.debit,
    degLength_apply,deg_quot,ng_deg,zero_sub]
  rfl

variable [SecondCountableTopology T.K]

lemma engine_ok : L.engine.Valid where
  rank _ := rfl
  scalar := ng_scalar
  pole h := L.pole_ng _ h
  deg X := (Bundle.deg_form (B.R.ofNG X)).trans (ng_deg X)

lemma boiler_ok : L.boiler.Valid where
  aid X := by
    change L.downArrow (aid X) = _
    rw [← L.liftArrow_aid,L.down_liftArrow]
    rfl
  seq {X Y Z f g} (hf : L.WireRat f) (hg : L.WireRat g) := by
    obtain ⟨_,_,rfl⟩ := hf
    obtain ⟨_,_,rfl⟩ := hg
    change L.downArrow _ = L.downArrow _ ≫ₐ L.downArrow _
    rw [← L.liftArrow_seq,L.down_liftArrow,L.down_liftArrow,L.down_liftArrow]
  add {X Y f g} (hf : L.WireRat f) (hg : L.WireRat g) := by
    obtain ⟨_,_,rfl⟩ := hf
    obtain ⟨_,_,rfl⟩ := hg
    change L.downArrow _ = L.downArrow _ + L.downArrow _
    rw [← L.liftArrow_add,L.down_liftArrow,L.down_liftArrow,L.down_liftArrow]
    rfl
  scalar a X := by
    change L.downArrow (B.R.scalarNG a X) = L.H.genericScalar L.scalarHom a _
    rw [← L.lift_scalar,L.down_liftArrow]
  rank X := (L.wire_rank X).trans (B.R.rkNG_aid X).symm
  pole {X Y f} (hf : L.WireRat f) := by
    have h := L.pole_lift (L.downArrow f)
    rw [hf.lift_down,L.pole_ng f hf] at h
    exact h.symm

omit [ResolutionAPI false] in
lemma boiler_tensor : L.boiler.Tensorial := by
  intro (X : B.R.NG) (Y : B.R.NG)
  let e := L.wireMul X Y
  let i := L.H.gen.iso e
  refine ⟨i, ?_, ?_⟩
  · change ((L.wire X).form.tensor (L.wire Y).form).reframe i = (L.wire (X ⊗ₒ Y)).form
    erw [Bundle.tensor_form, Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form]
    exact ⟨⟨e.hom,rfl⟩, ⟨e.inv,rfl⟩⟩
  intro f g (hf : L.WireRat f) (hg : L.WireRat g)
  have h := L.liftArrow_tensor (L.downArrow f) (L.downArrow g)
  rw [hf.lift_down,hg.lift_down] at h
  change (L.downArrow f ⊗ₐ L.downArrow g) ≫ₐ i.hom = i.hom ≫ₐ L.downArrow (f ⊗ₐ g)
  rw [← h,L.down_liftArrow]
  let t := L.downArrow f ⊗ₐ L.downArrow g
  change t ≫ₐ i.hom = i.hom ≫ₐ i.inv ≫ₐ t ≫ₐ i.hom
  erw [← Mor.seq_assoc i.hom,i.hom_inv,Mor.aid_seq]

public theorem running : L.Running where
  engine_valid := L.engine_ok
  form_tensor X Y := (B.R.ofNG X).tensor_form (B.R.ofNG Y)
  boiler_valid := L.boiler_ok
  boiler_tensorial := L.boiler_tensor
  liftArrow_pole := L.pole_lift
  liftArrow_genericScalar := L.lift_scalar

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
