module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PlainSurface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.BoothMatch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Plain.ScreenPlain
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.BoothReady
import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Good.SeatComplete
import OAI.NumberTheory.Langlands.AF.FormGenerates.MinusPlain

/-!
# Compatible cohomology on plain screens
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open Tower Screen Cohom

variable [ActiveTapeAPI] [BasedLiftAPI false] [BasedTestAPI] [RegularResolutionAPI]

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    {J : Type} [Finite J] {y : J} {U : T.Screen y}
    (h : U.Plain) {s : Seat U.F} (hs : s.Good)

include h in
private theorem coherent : U.R.Coherent := (h.exists_litBy (T.active y)).1

private def booth : U.Booth s where
  e := T.active y
  r := (h.exists_litBy (T.active y)).2.choose
  lit := (h.exists_litBy (T.active y)).2.choose_spec
  L := .full
  shows := U.shows_full.mpr h.full
  degree := h.degree
  seat := hs
  dense := Seat.coherent_dense s h.generates.minus

variable [OpticAPI] [KernelAPI] [PenaltyAPI] [HaveTiltTrick]
    [SecondCountableTopology T.K] (A : T.Atlas) [A.Valid] [A.Unit]

private theorem studioReady [U.R.Coherent] [LengthComplete s.H] :
    ((booth h hs).film A).Ready :=
  (booth h hs).ready A h.generates.minus (fun _ _ hf => hf.elim)

public theorem PlainSurface.exists [Serre.Available.{0}] [Film.Studio] :
    Nonempty (PlainSurface A) :=
  ⟨{ c := fun _ h _ hs =>
       have := coherent h
       have := hs.complete
       have := studioReady h hs A
       (Film.edit ((booth h hs).film A)).c
     correct := fun h _ hs =>
       have := coherent h
       have := hs.complete
       have := studioReady h hs A
       Booth.correct (Film.edit ((booth h hs).film A))
     reindex := fun f _ _ _ h k _ hs _ ht _ g hf =>
       have := coherent h
       have := coherent k
       have := hs.complete
       have := ht.complete
       have := studioReady h hs A
       have := studioReady k ht A
       (booth h hs).matches_across A (booth k ht) g h.generates.minus (T.reindex f) hf
         (fun _ hw _ => A.Γ_reindex f _ hw.le) (fun _ _ hn => hn.elim) }⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
