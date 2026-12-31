module

public import OAI.NumberTheory.Langlands.Port.PortStrip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedTensor
public import OAI.NumberTheory.Langlands.TensorPP.PortPP
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import OAI.NumberTheory.Langlands.WindowLeft
import OAI.NumberTheory.Langlands.Port.Laws

/-! # Transport through ports in a local window -/

public section

namespace OAI.NumberTheory.Langlands.Port

open ArithmeticIntersections Arith Place
open scoped Ac

variable {R : Arith} {v : R.Place} {A B : R.Bundle}

private theorem grow_act (e : IsoA A.inB B.inB) (a b : ℝ) (X : (v.redPP a b).pred A.inB) :
    Lat.act e (v.grow a b A X) = v.grow a b B ((v.redPP a b).map e.hom X) := by
  apply Lat.form_injective
  rw [Lat.form_act, Form.reframe_eq_iff]
  refine ⟨(v.integral_grow_iff a b A B e.hom ..).mpr le_rfl,
          (v.integral_grow_iff a b B A e.inv ..).mpr ?_⟩
  exact ((v.redPP a b).map_inv_hom e X).le

set_option backward.isDefEq.respectTransparency.types false in
theorem lat_grow (p : BPort A B) (a b : ℝ) (X : (v.redPP a b).pred A.inB) :
    p.lat (v.grow a b A X) = v.grow a b B ((v.redTensor a b).port p X) := by
  have hf : ∃ (D : R.Bundle) (e : IsoA (D.inB ⊗ₒ A.inB) B.inB),
      p = (inr D.inB A.inB).trans (ofIso e) := by
    obtain ⟨D,e,rfl⟩ := p.exists_mk
    refine ⟨D, (tBraid ..).symm.trans e, ?_⟩
    rw [inr, trans_mk_ofIso, ← IsoA.trans_assoc, IsoA.self_trans_symm, IsoA.refl_trans]
    rfl
  obtain ⟨D,e,rfl⟩ := hf
  rw [lat_trans, lat_inr, lat_ofIso, v.zero_tensor_grow, TensorPP.port_trans,
    TensorPP.port_inr, TensorPP.port_ofIso, v.redTensor_lcyl]
  exact grow_act (A := D.tensor A) e a b _

theorem sp_cut (p : BPort A B) (s : Specialization v) [s.Good] (a b : ℝ) (X : A.Cut) :
    s.sp a b B (p.cut X) = (v.redTensor a b).port p (s.sp a b A X) := by
  apply v.grow_injective
  rw [← lat_grow]
  exact (lat_strip ..).symm

end OAI.NumberTheory.Langlands.Port
