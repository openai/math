module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WireMatch
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
import OAI.NumberTheory.Langlands.LScalar
import OAI.NumberTheory.Langlands.StableWire
import OAI.NumberTheory.Langlands.TransverseWire

/-! Match via universal transverse projection in the neutral category. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Transverse
open scoped Ac

public theorem haveMatch [BaseStrongAPI] : HaveMatch where
  pair {B} _ _ {T} L {X Y} h := by
    have c : (TFun.id B.R.N).Compresses (len _) :=
      (BaseStrongAPI.strong B).universal.compresses (fun _ => rfl)
    rw [L.wire_rank, L.wire_rank] at h
    obtain ⟨W, hw, _, i⟩ := c.ambient (X := X) Y (Mor.IsIso.aid _).monic h
    refine ⟨W, ?_, ?_⟩
    · erw [L.wire_rank]
      exact one_pos.trans_eq hw.symm
    · let F := (L.horiz false).F
      let iso : IsoA (C := B.R.N) ((show B.R.N from X) ⊗ₒ W)
          ((show B.R.N from Y) ⊗ₒ W) := i.iso
      exact ⟨L.H.obj.iso ((F.mul X W).trans ((F.iso iso).trans (F.mul Y W).symm))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
