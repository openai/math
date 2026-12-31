module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mission
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Page

/-!
# Tube with posed slot diagram and gauge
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
@[expose] public section

structure Air (d : Type) [Fintype d] (X : L.Spool) where
  slot : L.Z → Diagram d L.H.B
  g (z) : Gauge (slot z) X.h
  C : CommAlgCat.{0} B.k
  p : Framed B.k d C
  act : L.Z → C →ₐ[B.k] X.End

namespace Air

def tube (s : Air d X) : Tube L.Z d X := ⟨s.C,s.p,s.act,fun z => (s.g z).lat⟩

structure Good (s : Air d X) : Prop where
  pos : X.Pos
  paints : L.yBack.Paints X s.act
  hor z : L.hScalar.Horizontal (s.slot z)
  based z : (s.g z).Based
  reads z : (s.g z).Reads s.p (fun c => KEnd.hom (s.act z c))

lemma Good.works {s : Air d X} (h : s.Good) : s.tube.Works L.yBack L.hScalar :=
  ⟨h.pos,h.paints,fun z => ⟨_,_,h.hor z,h.based z,h.reads z,rfl⟩⟩

end Air

/-- Mixed evaluation kernel diagram. Widths outside domain need no conditions. -/
structure Slate (d : Type) [Fintype d] (X : L.Spool) where
  air : Air d X
  base : Diagram d L.H.B
  eval (W) (z) : Mor (base W) (air.slot z W)

namespace Slate

variable (s : Slate d X) (D : Set (Width d))

def page (W : Width d) : Page X :=
  ⟨s.base W,fun z => s.air.slot z W,s.eval W,fun z => (s.air.g z).e W⟩

structure Good : Prop where
  air : s.air.Good
  nat {W V} (w : W ∈ D) (v : V ∈ D) (a : Division.Arrow W V) (z) :
    s.eval W z ≫ₐ (s.air.slot z).map a = s.base.map a ≫ₐ s.eval V z

inductive Leads : Width d → Width d → Prop
  | refl (W) : Leads W W
  | trans {U V W} : Leads U V → Leads V W → Leads U W
  | step {W} (x : d → GaussRat) : W ∈ D → (W + twice x) ∈ D → Leads W (W + twice x)

end Slate

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
