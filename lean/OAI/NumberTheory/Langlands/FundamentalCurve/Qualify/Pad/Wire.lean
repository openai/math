module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.QualifyTurn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic

/-!
# Member preservation by pads
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {R : Arith} [R.NeutralTensor]
variable {A B : R.N} (p : Pad (R.ofN A) (R.ofN B))

def arrow : Mor (p.Z ⊗ₒ A) B := p.e.hom

def wire (S : WireSys R.N) (X : S.pred A) : S.pred B :=
  S.map p.arrow (S.ten.lcyl p.Z X)

theorem wire_nat {S T : WireSys R.N} (f : S.Emb T) (X : S.pred A) :
    f (p.wire S X) = p.wire T (f X) := by
  simp only [wire, RawPP.Hom.app_map, Emb.app_lcyl]

theorem wires_pad (X : R.wires.pred A) :
    p.wire R.wires X = p.pad X := by
  rw [wire, wires_lcyl]
  rfl

theorem incl (S : R.wires.Sub) (X : S.sys.pred A) :
    S.incl (p.wire S.sys X) = p.pad (S.incl X) :=
  (p.wire_nat ..).trans (p.wires_pad _)

variable {H : Type} [Group H] {D : R.wires.SubRightAct H} {X : (R.ofN A).Cut}

theorem member (h : Member D A X) : Member D B (p.pad X) := by
  let Y : D.sub.sys.pred A := ⟨_, h⟩
  change Member D B (p.pad (D.sub.incl Y))
  rw [← p.incl]
  exact (p.wire _ Y).property

theorem turn_pad (h : Member D A X) (z : H) :
    turn D B z (p.pad X) = p.pad (turn D A z X) := by
  let Y : D.sub.sys.pred A := ⟨_, h⟩
  change D.eval (X := B) z (p.pad (D.sub.incl Y)) = p.pad (D.eval z (D.sub.incl Y))
  rw [← p.incl, D.eval_incl, D.eval_incl, wire_nat, p.incl]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad
