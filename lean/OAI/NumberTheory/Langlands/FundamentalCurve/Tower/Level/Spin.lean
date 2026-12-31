module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Air
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mint
public import OAI.NumberTheory.Langlands.StrictTransport
public import OAI.NumberTheory.Langlands.ResolutionArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictPost
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WireEnd

/-!
# Live and constant slot gauges from mounted plaques
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
open Pairing ED Forms
variable [Division] [Algebra K0 B.k] [L.BenchKit] [L.Running]
open scoped BenchKit
variable {X Y : L.Spool} {d : Type} [Fintype d]
open Spool
variable {U V : B.R.NG}
@[expose] public section

abbrev rise (L : T.Level) (z : L.Z) := (L.D.translate false z).toBasedAddMap

omit [Division] [Algebra K0 B.k] [L.BenchKit] [L.Running] in
lemma hard_wind (U V : B.R.NG) (z : L.Z) (f) :
    (hard L U).wind (hard L V) z f = (L.rise z).arrow f := by
  apply (hard L U).send_injective (hard L V)
  erw [send_wind,send_hard,send_hard]
  exact L.tr_liftArrow z f

omit [Division] [Algebra K0 B.k] in
def hardGale (L : T.Level) [L.BenchKit] [L.Running] (U : B.R.NG) (z : L.Z) :
    (hard L U).End →ₐ[B.k] (hard L U).End where
  toFun := (hard L U).gale z
  map_one' := map_one _
  map_mul' := map_mul _
  map_zero' := by
    change (hard L U).wind _ z 0 = 0
    erw [hard_wind, BasedAddMap.arrow, AF.map_zero, Mor.zero_seq, Mor.seq_zero]
    rfl
  map_add' x y := by
    change (hard L U).wind _ z (x+y) = (hard L U).wind _ z x + (hard L U).wind _ z y
    erw [hard_wind,hard_wind,hard_wind]
    unfold BasedAddMap.arrow
    erw [AF.map_add, Mor.add_seq,Mor.seq_add]
    rfl
  commutes' a := by
    let R := hard L U
    apply KEnd.ext
    apply R.send_injective R
    erw [R.send_wind]
    apply L.wires.score.tr_clear
    change L.wires.score.Clear (R.send R (KEnd.hom (algebraMap _ R.End a)))
    rw [← R.hom_sendEnd]
    rw [AlgHom.commutes,KEnd.hom_algebraMap]
    exact L.wires.clear_scalar _ _

namespace Plaque

variable {A : Diagram d L.H.B} (P : L.Plaque A)

abbrev spool := hard L P.tag

def live : Air d P.spool where
  slot z := A.post (L.rise z).bundleAF
  g z := P.g.push (X := show B.R.N from P.tag) (L.rise z)
  C := P.C
  p := P.p
  act z := (L.hardGale P.tag z).comp P.act

def still : Air d P.spool where
  slot _ := A
  g _ := P.g
  C := P.C
  p := P.p
  act _ := P.act

omit [L.BenchKit] [L.Running] [SecondCountableTopology T.K] in
lemma spool_pos : P.spool.Pos :=
  lt_of_lt_of_eq P.horizontal.pos (L.H.rank_iso (P.g.e 0))

lemma still_good : P.still.Good :=
  ⟨P.spool_pos,fun c => (show L.yBack.Valid from valid_gridBack).const
    (X := P.spool) (f := P.act c) (P.strictAct c),fun _ => P.horizontal,
    fun _ => P.strict.based,fun _ => P.reads⟩

variable [L.Outlook]

lemma live_strict (z) : (P.live.g z).Strict :=
  Gauge.Strict.push (L.rise z) P.strict
    (fun h => (L.D.translate false z).toTMap.strict (Outlook.rank_tr z) h)

set_option backward.isDefEq.respectTransparency.types false in
lemma live_good : P.live.Good where
  pos := P.spool_pos
  paints c := by
    have e := (P.spool.strict_send P.spool _).mpr (P.strictAct c)
    apply Spool.Crafted.back
    change L.denoms.Sends (fun z => P.spool.send P.spool (P.spool.wind P.spool z (P.act c)))
    simp_rw [Spool.send_wind]
    exact Wires.Denoms.Sends.vertical e
  hor := Outlook.tr P.horizontal
  based z := (P.live_strict z).based
  reads z := by
    intro W V a
    exact (P.g.op_push (L.rise z) a).trans
      ((congrArg _ (P.reads a)).trans (hard_wind P.tag P.tag z _).symm)

end Plaque

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
