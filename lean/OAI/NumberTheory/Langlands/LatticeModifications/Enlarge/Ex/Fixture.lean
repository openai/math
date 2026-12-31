module
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Formed
public import OAI.NumberTheory.Langlands.TrimProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Join
public import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Epoch

/-! # One configuration at X -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
open _root_.CategoryTheory DG Lab

open PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]

structure Fixture (K : Ac.{0}) [Tensor K] (T : Theme I) where
  u : Bonus.Port K T
  a : ℚ
  t : XP.Narrow u.x
  c : Seal.Mode
  q : Aglet I → Prop

namespace Fixture

variable (e : Fixture K T)

abbrev bill := e.t.bill e.u.U e.u.F e.a e.u.m
abbrev lab := (XP.wedge e.u.F e.a).cone
abbrev rail := XP.railPath e.u.F
abbrev paid := e.t.scene e.u.U e.u.F e.a e.u.m
abbrev gadget := e.t.gadget e.u.U e.u.F e.a e.u.m e.c
abbrev D := e.u.A.sec e.c
abbrev P := e.paid.sec e.c

abbrev G := e.u.oldTrim e.q
abbrev H := e.G.box (relief e.bill.edict.head.eff)
def yawZero : e.G.Map e.H := ⟨fun x => (x,0),fun a => .horizontal (H := relief e.bill.edict.head.eff) a 0⟩

abbrev bareIncl : e.G.Map e.u.A.seed :=
  (e.u.oldTrimMap e.q).comp e.u.join
abbrev paidIncl : e.H.Map e.paid.seed :=
  (e.u.oldTrimMap e.q).box (.id _)

abbrev X : e.G.Rep e.D.C.Obj := (e.u.A.gen e.c).pre e.bareIncl
abbrev Y : e.H.Rep e.P.C.Obj := (e.paid.gen e.c).pre e.paidIncl

lemma compatible : e.Y.pre e.yawZero = e.gadget.g.pre e.bareIncl := rfl

abbrev Credit (B : Venue.Writer (Option e.u.F)) :=
  BP.Credit e.c e.rail e.gadget (some B)
abbrev Maker := Exchange.Glacier.Maker e.t e.u.U e.u.F e.a e.u.m e.c

def operator {ι : Type} (R : Regalia ι) (z : ι → e.u.F → ℝ) : Venue.Writer (Option e.u.F) :=
  R.correction (fun i => XP.duo (z i) 0) (XP.duo 0 (-1))

structure Award (B : Venue.Writer (Option e.u.F)) (k : ℝ) (q : e.D.C.Obj → ℂ) : Prop where
  credit : e.Credit B k q
  maker {r v ι} (R : Regalia ι) (z : ι → e.u.F → ℝ) :
    R.Monic r → B = e.operator R z → e.Maker r v (v • q)
  unique {k₀ q₀} : e.Credit B k₀ q₀ → q = q₀

abbrev Funds (p : e.u.x.Buttons) (s : ℕ → ℕ) (d : Deck e.u.U) :=
  e.t.Funds e.u.U e.u.F e.a e.u.m p s d

end Fixture
end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
