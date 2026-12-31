module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Seat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.LitBy.ScreenLit
import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatExists
import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Horizontal seat in a screen -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J : Type} [Finite I] [Finite J] {x : I} {y : J}

namespace Screen.LitBy

variable {U : T.Screen y} {e : T.Active y} [e.Valid]
  {r : BasedMap U.F e.F} (h : U.LitBy e r)

include h

theorem neutral (X : B.R.N) : (U.bundle X).Neutral :=
  (h.strong.neutral_bundle_iff _).mp ((e.neutral_bundle X).of_iso (r.ciso X))

omit [e.Valid] in
theorem neutralTensor : U.R.NeutralTensor where
  unit := (h.strong.neutral_bundle_iff _).mp
    (NeutralTensor.unit.of_iso r.tc.unit.symm)
  tensor {A C} hA hC := (h.strong.neutral_bundle_iff _).mp
    ((((h.strong.neutral_bundle_iff A).mpr hA).tensor
      ((h.strong.neutral_bundle_iff C).mpr hC)).of_iso (r.tc.mul _ _).symm)

theorem exists_seat : ∃ s : Seat U.F, s.Good := by
  have := h.neutralTensor
  exact Seat.exists_good h.neutral

omit [e.Valid] h
theorem scales (_ : U.LitBy e r) : (U.F.seq U.R.genT).Scales 1 := by
  let j : BasedMap B.R.nInclT e.F := e.m.based (.refl _)
  have hb : (B.R.nInclT.seq B.R.genT).Scales 1 :=
    AF.scales_one_iff.mpr ⟨B.R.exact_nGen, fun _ => rfl⟩
  have he := (hb.one_seq (AF.scales_one_iff.mpr ⟨j.exactG, j.rank_eq⟩)).of_iso j.gAI
  exact (he.of_iso r.gAI.symm).of_seq_one (AF.scales_one_iff.mpr ⟨r.exactG, r.rank_eq⟩)

include h
theorem scales_wire {s : Seat U.F} (hs : s.Good) : s.wire.Scales 1 :=
  hs.scales_wire h.scales

end Screen.LitBy
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
