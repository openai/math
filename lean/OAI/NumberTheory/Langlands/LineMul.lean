module

public import OAI.NumberTheory.Langlands.LineExpr
public import OAI.NumberTheory.Langlands.TFun.PFCoh
import OAI.NumberTheory.Langlands.AF.AFIso

/-! Tensor products reduce to line expressions up to wire iso -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open ArithmeticIntersections Arith

variable {ι : Type} {C : Ac.{0}} [Tensor C] {X Y Z : C} {R : Arith}

/-- Generic realization of a bundle tensor functor. -/
abbrev TFun.wgen (F : TFun C R.B) := F.seq R.genT

namespace ArithmeticIntersections.Arith.LineExpr

/-- Evaluation in `wgen` notation. -/
def ev (F : TFun C R.B) (l : ι → R.UnitForm)
    (e : LineExpr ι X) : Form (F.wgen X) :=
  e.eval F.toAF l

theorem ev_bip (F : TFun C R.B) (l : ι → R.UnitForm)
    (e : LineExpr ι X) (d : LineExpr ι Y) :
    (e.bip d).ev F l = F.wgen.pfBip (e.ev F l) (d.ev F l) := rfl

theorem ev_shift (F : TFun C R.B) (l : ι → R.UnitForm) (i : ι)
    (e : LineExpr ι X) : (e.shift i).ev F l = l i +ᵥ e.ev F l := rfl

/-- Tensor product expressible uniformly. -/
def RepMul (e : LineExpr ι X) (d : LineExpr ι Y) : Prop :=
  ∃ (Z : C) (p : LineExpr ι Z) (f : IsoA Z (X ⊗ₒ Y)),
    ∀ {R : Arith} (F : TFun C R.B) l,
      (p.ev F l).reframe (F.wgen.iso f) = F.wgen.pfMul (e.ev F l) (d.ev F l)

theorem RepMul.symm {e : LineExpr ι X} {d : LineExpr ι Y}
    (h : e.RepMul d) : d.RepMul e := by
  obtain ⟨Z,p,f,h⟩ := h
  refine ⟨Z,p,f.trans (tBraid ..),?_⟩
  intro R F l
  rw [AF.iso_trans, Form.reframe_trans, h, F.wgen.pf_braid]

private theorem repMul_left (d : LineExpr ι Y) (hw : ∀ X : C, (wire X).RepMul d)
    (e : LineExpr ι X) : e.RepMul d := by
  induction e with
  | wire X => exact hw X
  | shift i e he =>
    obtain ⟨Z,p,f,h⟩ := he
    refine ⟨Z,p.shift i,f,?_⟩
    intro R F l
    rw [ev_shift, ev_shift, Form.vadd_reframe, h, TFun.pfMul, TFun.pfMul,
      Form.vadd_tensor, Form.vadd_reframe]
  | bip e e' h h' =>
    obtain ⟨_,p,f,h⟩ := h
    obtain ⟨_,p',f',h'⟩ := h'
    refine ⟨_, p.bip p', (bip.iso f f').trans ((tRight Y).bipIso ..).symm, ?_⟩
    intro R F l
    rw [ev_bip, ev_bip, AF.iso_trans, Form.reframe_trans, TFun.pf_bip, h, h',
      AF.iso_symm, Form.reframe_eq_iff_reframe_symm, IsoA.symm_symm, TFun.pf_distrib]

theorem repMul (e : LineExpr ι X) (d : LineExpr ι Y) : e.RepMul d := by
  refine repMul_left _ (fun _ => RepMul.symm (repMul_left _ ?_ _)) _
  intro _
  refine ⟨_, wire _, .refl _, ?_⟩
  intro R F l
  rw [AF.iso_refl, Form.reframe_refl]
  exact ((Reform.of F).tensor ..).symm

end ArithmeticIntersections.Arith.LineExpr
end OAI.NumberTheory.Langlands
