module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Seat
import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatMaker
import OAI.NumberTheory.Langlands.TFun.MeasuredHull
import OAI.NumberTheory.Langlands.FunctorStrict
import OAI.NumberTheory.Langlands.TransformationBasic
import OAI.NumberTheory.Langlands.FunctorExt
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.EquivBasic

/-! # Building horizontal category of neutral subquotients of wires -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Seat

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {W : Ac.{0}} [Tensor W] {F : TFun W R.B}
  [R.NeutralTensor]

/-- Existence: take all neutral subquotients of wires. -/
theorem exists_good (h : ∀ X, (F.bundle X).Neutral) : ∃ s : Seat F, s.Good := by
  let G : TFun W R.N := R.nSub.liftT F h
  have hG : G.seq R.nInclT = F := by
    refine TFun.hext (fun _ => rfl) (fun _ => .rfl)
      (fun X Y => heq_of_eq (IsoA.ext ?_)) (heq_of_eq (IsoA.ext ?_))
    · exact Mor.aid_seq (F.mul X Y).hom
    · exact Mor.aid_seq F.unit.hom
  obtain ⟨H, ab, tens, meas, tm, wire, I, dense, sat, scales, hw⟩ := G.measured_hull
  have hw' : wire.seq (I.seq R.nInclT) = F := by rw [← TFun.seq_assoc, hw, hG]
  let s : Seat F := {
    H := H
    wire := wire
    emb := I.seq R.nInclT
    iso := (TI.refl _).copyEnds rfl hw' }
  refine ⟨s, good_of_i _ dense (fun X => R.neutral_ofN (I X))
    (sat.exact.seq R.exact_nObj) (sat.faithful.seq R.faithful_nObj)
    (sat.full.seq R.full_nObj) ?_ ?_⟩
  · exact scales.one_seq (AF.scales_one_iff.mpr ⟨R.exact_nGen, fun _ => rfl⟩)
  · intro X x hx
    obtain ⟨y, hy⟩ := exists_nObj_sub (X := I X) x hx
    obtain ⟨z, rfl⟩ := sat.sub_surj X y
    exact ⟨z, (sat.exact.seq_sub R.nObj z).trans hy⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Seat
