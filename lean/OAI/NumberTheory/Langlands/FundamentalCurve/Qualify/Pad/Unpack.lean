module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Tensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Gap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Unpacking the pad
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith
open scoped Ac

namespace Pad

variable {R : Arith} {E D : R.Bundle} (p : Pad E D)

def unpack (Y : D.Cut) : (p.carrier.tensor E).Cut := p.iso.inv.push Y

theorem unpack_pad (X) : p.unpack (p.pad X) = (tLeft p.carrier.gen).sub X := by
  rw [unpack, p.formula, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

theorem spec_unpack {v : R.Place} (s : Specialization v) [s.Good] (x y)
    (Y : D.Cut) :
    s.sp x y _ (p.unpack Y) = (p.e.inv ▷ₐ v.window x y).push (s.sp x y D Y) :=
  (s.push_sp_monic _ _ _ _
    ((v.reduce x y).map_isIso p.e.inv_isIso).monic Y).symm

theorem unpack_degree (Y) :
    (p.carrier.tensor E).d (p.unpack Y) = D.d Y :=
  Bundle.d_map_iso D (p.carrier.tensor E) p.e.symm Y

theorem unpack_dist (X Y) : dist (p.unpack X) (p.unpack Y) = dist X Y := by
  exact congrArg₂ (· + ·) (gap_iso p.iso.symm X Y) (gap_iso p.iso.symm Y X)

theorem unpack_inf (X Y) : p.unpack (X ⊓ Y) = p.unpack X ⊓ p.unpack Y :=
  p.iso.symm.hom_monic.push_inf ..

theorem unpack_sup (X Y) : p.unpack (X ⊔ Y) = p.unpack X ⊔ p.unpack Y :=
  Mor.push_sup ..

theorem extend_iso_inv (T : R.Bundle) :
    (p.extend T).iso.inv = p.iso.inv ▷ₐ T.gen ≫ₐ (tAssoc p.carrier.gen E.gen T.gen).hom := by
  change (D.tensor T).map (p.carrier.tensor (E.tensor T))
    (p.e.inv ▷ₐ T.obj ≫ₐ (tAssoc _ _ _).hom) = _
  rw [Bundle.map_seq _ ((p.carrier.tensor E).tensor T),
    Bundle.map_tAssoc_hom, Bundle.map_tensor, Bundle.map_aid]
  rfl

theorem unpack_head {Y X} (h : p.unpack Y = (tRight E.gen).sub X) (T : R.Bundle) :
    (p.extend T).unpack ((tRight T.gen).sub Y) = (tRight (E.tensor T).gen).sub X := by
  rw [unpack] at h
  erw [unpack, extend_iso_inv, Mor.seq_push, ← Sb.tensor_top,
    Sb.push_tensor, Mor.aid_push, h, ← Sb.tensor_top, Sb.assoc_push_tensor,
    Sb.top_tensor_top, Sb.tensor_top]
  rfl

variable [R.NeutralTensor]

theorem unpack_left (A W : R.N) (X : (R.ofN A).Cut) :
    (left A W).unpack ((right A W).pad X) = (tRight (R.ofN W).gen).sub X := by
  rw [right_pad]
  change (((R.ofN A).tensor (R.ofN W)).map ((R.ofN A).tensor (R.ofN W)) (aid _)).push _ = _
  rw [Bundle.map_aid, Mor.aid_push]

end Pad
end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
