module

public import OAI.NumberTheory.Langlands.WireSys.FromFlat
public import OAI.NumberTheory.Langlands.WireOp
import OAI.NumberTheory.Langlands.WireSys.OpBasic

/-!
# Opposite flatness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


variable {K : Ac} [Tensor K] {S : WireSys K} {X : K} {p : S.pred X}

theorem Flat.to_op (h : S.Flat p) : S.op.Flat (S.toOp _ p) := by
  intro Y q
  obtain ⟨q', rfl⟩ := (S.toOp Y.unop).surjective q
  exact sub_eq_zero.mp ((S.rk_rect_toOp_sub p q').trans (sub_eq_zero.mpr (h q')))

theorem FromFlat.to_op (h : S.FromFlat p) : S.op.FromFlat (S.toOp _ p) := by
  obtain ⟨T,e,q,rfl,hq⟩ := h
  exact ⟨_, e.op, _, rfl, hq.to_op⟩

end OAI.NumberTheory.Langlands.WireSys
