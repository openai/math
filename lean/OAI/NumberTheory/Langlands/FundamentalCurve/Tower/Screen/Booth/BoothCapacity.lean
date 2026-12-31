module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.Stamp
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.CapacityStrong
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacitySb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.SeeSection
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PenaltyActiveFocus

/-!
# Capacity and focus formulas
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

theorem capacity [U.R.Coherent] {X} (w) (S : Sb (U.bundle X).obj) :
    U.R.capacity w S.obj = b.e.R.capacity w (b.r.sub S).obj := by
  rw [← b.lit.strong.capacity, BasedAddMap.sub,
    b.e.R.capacity_push_of_monic w (b.r.ciso X).hom_monic]
  apply b.e.R.capacity_iso
  exact (b.r.exactC.map_monic S.incl_monic).iso (b.r.c.sub S).incl_monic
    (b.r.c.sub S).range_incl.symm

theorem focus_le [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [ActiveTapeAPI] [KernelAPI] [HaveTiltTrick] {w} (hw : 0 < w) :
    b.focus A ≤ A.label.source.focusing w 1 := by
  rw [← b.e.focusing_atlas A]
  exact (b.good A).focus_width le_rfl hw

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth
