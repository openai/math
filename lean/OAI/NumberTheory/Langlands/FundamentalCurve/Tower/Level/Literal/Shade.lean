module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Gear
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Craft
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.End

/-!
# Shade: background on the full poses
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X Y Z : L.Spool}
variable {d e : Type} [Fintype d] [Fintype e]
variable {n : ℕ}

attribute [local instance low] InnerProductSpace.complexToReal

variable [SecondCountableTopology T.K] [L.BenchKit]
open scoped BenchKit
open Wires.Denoms


def Shade (f : Poses L n → X.End) : Prop :=
  L.denoms.Background (context L n) (fun p => X.send X (KEnd.hom (f p)))

def Color {C : Type} [CommRing C] [Algebra B.k C] (ρ : Poses L n → C →ₐ[B.k] X.End) : Prop :=
  ∀ x, Shade (fun p => ρ p x)

def troupe (L : T.Level) (n : ℕ) : Club L n where
  has a := Color a.act

variable {f g : Poses L n → X.End}

namespace Shade

omit [Division] [Algebra K0 B.k]

lemma wr (h : Shade f) (Y) : Shade (fun p => X.wr Y (f p)) :=
  (Background.wr h Y.tag).congr (fun _ => (X.send_wr ..).symm)

lemma wl (h : Shade f) (Y : L.Spool) : Shade (fun p => Y.wl X (f p)) :=
  (Background.wl h Y.tag).congr (fun _ => (X.send_wl ..).symm)

lemma add (h : Shade f) (k : Shade g) : Shade (f+g) := by
  apply (Background.add h k).congr
  intro p
  rw [Pi.add_apply, Pi.add_apply, map_add, X.send_add]

lemma mul (h : Shade f) (k : Shade g) : Shade (f*g) := by
  apply (Background.seq k h).congr
  intro p
  rw [Pi.mul_apply, KEnd.hom_mul, X.send_seq]


lemma scalar [L.Running] (hn : 0 < n) (x) :
    Shade (n := n) (fun _ => algebraMap B.k X.End x) := by
  unfold Shade
  beta_reduce
  rw [← X.hom_sendEnd, AlgHom.commutes]
  exact Background.clear hn (L.wires.clear_scalar _ _)

lemma morph (hn : 0 < n) (t : Mor X.h.inB X.h.inB) :
    Shade (n := n) (X := X) (fun _ => L.H.gen.map t) :=
  Background.clear hn ((X.clear_send X _).mpr (by exact ⟨t,rfl⟩))

end Shade

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
