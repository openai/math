module

public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.BoothSource
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Capture.CaptureFilm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.CapacityStrong
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor

/-!
# Capturing at the booth
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open Cohom

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {U : T.Screen y} {s : Seat U.F}
    (b : U.Booth s)
    (A : T.Atlas) [A.Valid]
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [ActiveTapeAPI] [OpticAPI]

variable [A.Unit] [U.R.Coherent]

omit [B.R.NeutralTensor] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [ActiveTapeAPI] [OpticAPI] [A.Unit] in
private theorem use (p) : p ∈ A.tape.uses := by simp [A.uses]

def capture : Capture s.i (A.chTape s) (b.label A) (b.focus A) where
  neutral X := (b.seat.neutral X).obj
  rank := b.seat.rk_i
  exact := b.seat.exact
  dense := b.dense
  id p _ hu := by
    change s.wire.map _ = aid _
    rw [← s.wire.map_aid]
    exact congrArg s.wire.map (show A.rad p hu.le hu.le = aid _ from
      A.tapeValid.radT_self (use A p) hu.le)
  trans p u v w hu h k := by
    change s.wire.map _ ≫ₐ s.wire.map _ = _
    rw [← AF.map_seq]
    apply congrArg s.wire.map
    exact A.tapeValid.radT_trans (use A p) hu.le h k
  comm p q u v w z hu h k hz e := by
    change s.wire.map _ ≫ₐ s.wire.map _ = s.wire.map _ ≫ₐ s.wire.map _
    rw [← AF.map_seq, ← AF.map_seq]
    apply congrArg s.wire.map
    exact A.tapeValid.radT_comm (use A p) (use A q) hu.le h k (by linarith)
  monic p u v hu h := by
    obtain ⟨i,hi⟩ := A.tapeValid.radT_split (use A p) hu.le h
    let j : Mor (A.wire (hu.le.trans h)) (A.wire hu.le) := i
    change A.rad p hu.le (hu.le.trans h) ≫ₐ j = aid _ at hi
    change (s.wire.map _).Monic
    apply Mor.Monic.of_seq (g := s.wire.map j)
    rw [← AF.map_seq, hi, AF.map_aid]
    exact (Mor.IsIso.aid _).monic
  optic := b.optic A
  mult := A.mult
  uses := by exact use A
  φ := b.r.cT
  preserves := b.r.exactC
  capacity := by exact b.lit.strong.capacity
  rankφ Y := (b.e.R.rank_iso (b.r.fiber.app Y)).trans (b.r.rank_eq _)
  uncharged X := ((b.lit.strong.neutral_bundle_iff _).mpr (b.seat.neutral X)).obj
  width hw := b.frame.app (A.wire hw.le)
  commutes p _ _ hu hv _ := b.frame.natural (A.rad p hu.le hv.le)

abbrev film [LengthComplete s.H] := (b.capture A).film

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth
