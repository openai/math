module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.BoothCapture
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.SatPair
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.SatPairMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import OAI.NumberTheory.Langlands.FundamentalCurve.LayerSwap

/-!
# Booth frames on inputs and sample outputs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open Cohom

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {U : T.Screen y} {s : Seat U.F}
    (b : U.Booth s)

variable {X : B.R.N}

theorem frame_base (S : Sb (U.bundle X).obj) :
    (b.frame.app X).hom.push (b.r.c.sub ((s.ciso X).inv.push S)) = b.r.sub S := by
  change (b.r.c.map (s.ciso X).hom ≫ₐ (b.r.ciso X).hom).push _ = _
  rw [Mor.seq_push, ← b.r.exactC.sub_push, ← Mor.seq_push]
  rw [IsoA.inv_hom, Mor.aid_push]
  rfl

theorem frame_sub (V : Sb (s.wire X)) :
    (s.i.seq b.r.cT).atSub (b.frame.app X) V =
      (b.e.F.bundle X).sat (b.e.cut (U.see (s.cut V))) := by
  have hr := (b.seat.clear_cut V).asRat
  rw [← b.lit.cut, ← b.r.sub_sat hr, b.seat.sat_cut, ← b.frame_base, Seat.sub,
    ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push, AF.atSub]
  congr 1
  exact b.seat.exact.seq_sub _ _

variable
    (A : T.Atlas) [A.Valid]
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [ActiveTapeAPI] [OpticAPI]
    [A.Unit] [U.R.Coherent]

theorem frame_piece {w} (hw : 0 < w)
    (V : Sb (s.wire (A.wire hw.le ⊗ₒ X))) {p : (T.prod J).pred (A.wire hw.le ⊗ₒ X)}
    (hp : U.see (s.cut V) = p) (hc : (T.const y).mem p) :
    ((b.e.F.bundle (A.wire hw.le)).obj ◁ₐ (b.frame.app X).hom).push
      ((b.capture A).piece hw ((s.wire.mul _ _).inv.push V)) = b.e.sat₂ p := by
  refine (LayerSwap.split b.frame (b.seat.exact.seq b.r.exactC) V).trans ?_
  rw [b.frame_sub, hp, b.e.sat₂_eq hc]
  exact (b.e.wet.mul _ _).symm.push_eq_pull _
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth
