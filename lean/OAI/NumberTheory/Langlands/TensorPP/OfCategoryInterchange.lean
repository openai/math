module

public import OAI.NumberTheory.Langlands.TensorPP.OfCategory
public import OAI.NumberTheory.Langlands.TensorSbBasic

/-! Tensor PP interchange in a tensor-exact category. -/

public section

namespace OAI.NumberTheory.Langlands.TensorPP

open CategoryTheory.Langlands

open scoped Ac

variable (C : Ac) [Tensor C] [Abel C] [TensorExact C]

theorem ofCategory_lcyl (X : C) {Y : C} (p : Sb Y) :
    (ofCategory C).lcyl X p = (tLeft X).sub p := by
  change (tBraid Y X).hom.push ((tRight X).sub p) = _
  rw [← Sb.tensor_top, Sb.braid_push_tensor, Sb.top_tensor]

theorem ofCategory_rect {X Y : C} (p : Sb X) (q : Sb Y) :
    (ofCategory C).rect p q = p.tensor q := by
  rw [rect, ofCategory_lcyl, ofCategory_cyl, Sb.tensor_eq_inf]

theorem ofCategory_interchange : (ofCategory C).Interchange := by
  intro X X' Y f p q
  rw [ofCategory_rect, ofCategory_rect]
  change Sb X at p
  change Sb Y at q
  change (f ⊗ₐ aid Y).push (p.tensor q) = (f.push p).tensor q
  rw [Sb.push_tensor, Mor.aid_push]

end OAI.NumberTheory.Langlands.TensorPP
