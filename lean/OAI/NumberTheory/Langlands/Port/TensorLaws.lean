module

public import OAI.NumberTheory.Langlands.Port.Tensor
public import OAI.NumberTheory.Langlands.Port.TensorEnd
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Laws for tensor product of ports -/

public section
namespace OAI.NumberTheory.Langlands.Port

open scoped Ac

variable {C : Ac} [Tensor C] {X X' X'' Y Y' Y'' Z Z' : C}

theorem ofIso_tensor (e : IsoA X X') (d : IsoA Y Y') :
    ofIso (e.tensor d) = (ofIso e).tensor (ofIso d) := by
  unfold ofIso
  rw [tensor_mk]
  exact mk_eq_mk.mpr ⟨(tLUnit _).symm, by unfold tInterchange; strings⟩

@[simp] theorem refl_tensor (X Y : C) :
    (refl X).tensor (refl Y) = refl (X ⊗ₒ Y) := by
  rw [refl, refl, ← ofIso_tensor, show (IsoA.refl X).tensor (IsoA.refl Y) = .refl _ by strings]
  rfl

theorem tensor_trans_tensor (p : Port X X') (q : Port Y Y')
    (p' : Port X' X'') (q' : Port Y' Y'') :
    (p.tensor q).trans (p'.tensor q') = (p.trans p').tensor (q.trans q') := by
  cases p; cases q; cases p'; cases q'
  simp only [tensor_mk, trans_mk]
  exact mk_eq_mk.mpr ⟨tInterchange .., by unfold tInterchange; strings⟩

theorem inl_trans_tensor (p : Port X X') (q : Port Y Y') :
    (inl X Y).trans (p.tensor q) = p.trans (inl X' Y') := by
  cases p with | mk P a =>
  cases q with | mk Q b =>
  simp only [inl, tensor_mk, trans_mk]
  refine mk_eq_mk.mpr ⟨(tAssoc ..).symm.trans
    (((tBraid Y P).tensor (.refl Q)).trans
    ((tAssoc ..).trans ((IsoA.refl _).tensor b))), ?_⟩
  unfold tInterchange; strings

theorem inr_trans_tensor (p : Port X X') (q : Port Y Y') :
    (inr X Y).trans (p.tensor q) = q.trans (inr X' Y') := by
  cases p with | mk P a =>
  cases q with | mk Q b =>
  simp only [inr, tensor_mk, trans_mk]
  refine mk_eq_mk.mpr ⟨(tAssoc ..).symm.trans
    ((a.tensor (.refl Q)).trans (tBraid ..)), ?_⟩
  unfold tInterchange; strings

theorem insert_tensor (p : Port X X') (q : Port Y Y') (f : Mor X X) (g : Mor Y Y) :
    (p.tensor q).insert (f ⊗ₐ g) = p.insert f ⊗ₐ q.insert g := by
  rw [← wr_seq_wl, ← insert_inl, ← insert_inr, insert_seq, ← insert_trans, ← insert_trans,
    inl_trans_tensor, inr_trans_tensor, insert_trans, insert_trans, insert_inl, insert_inr,
    wr_seq_wl]

theorem insertIso_tensor (p : Port X X') (q : Port Y Y') (e : IsoA X X) (d : IsoA Y Y) :
    (p.tensor q).insertIso (e.tensor d) = (p.insertIso e).tensor (q.insertIso d) :=
  IsoA.ext (insert_tensor ..)

theorem map_tensor {D : Ac} [Tensor D] (F : TFun C D) (p : Port X X') (q : Port Y Y') :
    (ofIso (F.mul X Y)).trans ((p.tensor q).map F) =
      ((p.map F).tensor (q.map F)).trans (ofIso (F.mul X' Y')) := by
  cases p; cases q
  simp only [tensor_mk, map_mk, trans_mk_ofIso, trans_ofIso_mk]
  exact mk_eq_mk.mpr ⟨(F.mul ..).symm, by unfold tInterchange; strings [F]⟩

theorem tensor_braid (p : Port X X') (q : Port Y Y') :
    (p.tensor q).trans (ofIso (tBraid X' Y')) =
      (ofIso (tBraid X Y)).trans (q.tensor p) := by
  cases p; cases q
  simp only [tensor_mk, trans_mk_ofIso, trans_ofIso_mk]
  exact mk_eq_mk.mpr ⟨tBraid .., by unfold tInterchange; strings⟩

theorem tensor_assoc (p : Port X X') (q : Port Y Y') (r : Port Z Z') :
    ((p.tensor q).tensor r).trans (ofIso (tAssoc X' Y' Z')) =
      (ofIso (tAssoc X Y Z)).trans (p.tensor (q.tensor r)) := by
  cases p; cases q; cases r
  simp only [tensor_mk, trans_mk_ofIso, trans_ofIso_mk]
  exact mk_eq_mk.mpr ⟨tAssoc .., by unfold tInterchange; strings⟩

theorem tensor_lunit (p : Port X X') :
    ((refl _).tensor p).trans (ofIso (tLUnit X')) = (ofIso (tLUnit X)).trans p := by
  cases p
  conv_lhs => arg 1; arg 1; unfold refl ofIso
  rw [tensor_mk, trans_mk_ofIso, trans_ofIso_mk]
  exact mk_eq_mk.mpr ⟨tLUnit _, by unfold tInterchange; strings⟩

theorem tensor_runit (p : Port X X') :
    (p.tensor (refl _)).trans (ofIso (tRUnit X')) = (ofIso (tRUnit X)).trans p := by
  cases p
  conv_lhs => arg 1; arg 2; unfold refl ofIso
  rw [tensor_mk, trans_mk_ofIso, trans_ofIso_mk]
  exact mk_eq_mk.mpr ⟨tRUnit _, by unfold tInterchange; strings⟩

end OAI.NumberTheory.Langlands.Port
