module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.BoothCapture
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.StampGamma
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Studio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.ScreenCohom
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.StampTest
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.RR.CutRank
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.LitBy.ScreenSeat

/-!
# Perfect samples give correct cohomology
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
    [A.Unit] [U.R.Coherent] [LengthComplete s.H]

variable {A b} [Serre.Available.{0}] (d : (b.film A).Edition)

theorem Stamp.read {w} {hw : 0 < w} {X} {S : Sb (U.bundle X).obj}
    {p : (T.prod J).pred (A.wire hw.le ⊗ₒ X)} (h : b.Stamp A hw S p) :
    U.see (s.cut (d.c.wireCutLeft hw S)) = p := by
  obtain ⟨V,hv⟩ := h.lift
  have he := (len_faithful _).sb_eq ((h.hits hv).trans (d.still hw _))
    ((h.length hv).trans (d.rr.len_cut d.good hw _).symm)
  rw [wireCutLeft, ← he, ← Mor.seq_push, IsoA.inv_hom, Mor.aid_push, hv]

theorem correct [KernelAPI] [PenaltyAPI] [HaveTiltTrick] : U.Correct d.c where
  geometry hpq := ⟨d.good,d.koszul hpq,d.rr,b.seat,b.lit.scales_wire b.seat,inferInstance⟩
  sections _ hw X x hx := by
    rw [wireCut, b.seat.cut_push]
    refine (U.emb.app_map (tBraid _ X).hom _).trans ?_
    change (T.prod _).map _ (U.see _) = _
    rw [(b.stamp_Γ A hw hx).read d, Atlas.Γ, ← PP.map_seq]
    simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth
