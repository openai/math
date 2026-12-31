module

import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.Port.TensorEnd
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.TensorPP.OfCategory
import OAI.NumberTheory.Langlands.TensorPP.PortPP

/-! # Port action on subobjects -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Port

open CategoryTheory.Langlands

open scoped Ac

variable {A : Ac} [Abel A] [Tensor A] [TensorExact A] {X Y Z : A}

/-- Place a subobject. -/
def sub (p : Port X Y) (U : Sb X) : Sb Y :=
  (TensorPP.ofCategory A).port p U

theorem sub_mk (P : A) (e : IsoA (X ⊗ₒ P) Y) (U : Sb X) :
    (mk P e).sub U = e.hom.push ((tRight P).sub U) := by rfl

theorem sub_ofIso (e : IsoA X Y) (U : Sb X) :
    (ofIso e).sub U = e.hom.push U :=
  (TensorPP.ofCategory A).port_ofIso e U

@[simp] theorem sub_refl (U : Sb X) : (refl X).sub U = U :=
  (TensorPP.ofCategory A).port_refl U

@[simp] theorem sub_inl (U : Sb X) (Y : A) :
    (inl X Y).sub U = (tRight Y).sub U :=
  (TensorPP.ofCategory A).port_inl Y U

@[simp] theorem sub_inr (X : A) (U : Sb Y) :
    (inr X Y).sub U = (tLeft X).sub U := by
  rw [inr, sub_mk]
  rw [← Sb.tensor_top, Sb.braid_push_tensor, Sb.top_tensor]

theorem sub_trans (p : Port X Y) (q : Port Y Z) (U : Sb X) :
    (p.trans q).sub U = q.sub (p.sub U) :=
  (TensorPP.ofCategory A).port_trans p q U


variable (p : Port X Y)

theorem sub_mono : Monotone p.sub := (TensorPP.ofCategory A).port_mono p

@[simp] theorem sub_top : p.sub ⊤ = ⊤ := (TensorPP.ofCategory A).port_top p

@[simp] theorem sub_bot : p.sub ⊥ = ⊥ := (TensorPP.ofCategory A).port_bot p

theorem sub_sup (U V : Sb X) : p.sub (U ⊔ V) = p.sub U ⊔ p.sub V :=
  (TensorPP.ofCategory A).port_sup p U V

theorem sub_inf (U V : Sb X) : p.sub (U ⊓ V) = p.sub U ⊓ p.sub V :=
  (TensorPP.ofCategory A).port_inf p U V

theorem sub_push (f : Mor X X) (U : Sb X) :
    p.sub (f.push U) = (p.insert f).push (p.sub U) := by
  obtain ⟨P,e,rfl⟩ := p.exists_mk
  rw [sub_mk, sub_mk, (tRight_exact _).sub_push, ← Mor.seq_push, ← Mor.seq_push,
    hom_insert_mk]
  rfl

theorem sub_pull (f : Mor X X) (U : Sb X) :
    p.sub (f.pull U) = (p.insert f).pull (p.sub U) := by
  obtain ⟨P,e,rfl⟩ := p.exists_mk
  rw [sub_mk, sub_mk, (tRight_exact _).sub_pull, insert_mk,
    Mor.seq_pull, Mor.seq_pull, e.hom_monic.pull_push, e.push_eq_pull]
  rfl


theorem sub_ker (f : Mor X X) :
    p.sub f.ker = (p.insert f).ker := by simpa using sub_pull p f ⊥

theorem sub_range (f : Mor X X) :
    p.sub f.range = (p.insert f).range := by simpa using sub_push p f ⊤

end OAI.NumberTheory.Langlands.Port

