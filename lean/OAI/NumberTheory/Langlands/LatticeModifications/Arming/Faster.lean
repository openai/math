module

public import OAI.NumberTheory.Langlands.LatticeModifications.Arming.Entry
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Glistens.Glisten
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Thin
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Admit

/-! Regime of systems to use as targets for acceleration. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Arming

set_option autoImplicit false
open ArithmeticIntersections Arith DG Solo Supply Emission Exchange.Borealis Pair.Illum

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
  {W : Palace S}

abbrev star (P : Pulp W) := W.hall.globe P.seat.dress
abbrev inclusion (P : Pulp W) : TFun W.B.R.N.op (star P).H :=
  P.seat.dress.m.wire

/-- Policies for actor and neutral directions. -/
structure Policies (P : Pulp W) : Prop where
  attained : P.seat.sys.Attained
  bright : (star P).Bright

  neutral : Entry (star P) (inclusion P) (.id _)
  actor : Entry (star P) (.id (star P).H) (.id _)
  actor_hc : (TFun.id (star P).H).HC

variable [VelocityKit.{0}]

/-- Faster systems at a palette. Use `pad` at any valid tempo to get a
pad on any such frame; `use_pad` to enter with any fitting pad.
Actor credentials independent of speed. -/
structure Faster (P : Pulp W) (F : Face) : Prop extends Policies P where
  viable : P.Viable

  dimension : F.light P.degree = S.clock.totalDim

  pad {I : Type} {U : UFrame I} (t : Tempo U) :
    t.Valid → ∃ q : P.SeatPad U, q.tempo = t ∧ (P.patch I).Fits ⊤ F P.face q

  use_deck {I : Type} {U : UFrame I} {d m} :
    P.RankDeck F d m →
      ((star P).years I).Age U (P.seat.dials I) P.degree d F m ∧ Equipped (star P) U F m

  use_pad {I : Type} {U : UFrame I} {q : P.SeatPad U} :
    (P.patch I).Fits ⊤ F P.face q →
      P.RankDeck F {q.card} q.data ∧
      ∀ c, ((P.seat.years I).venue U c F q.data).P.Nominal (P.panels F)

end OAI.NumberTheory.Langlands.LatticeModifications.Arming
