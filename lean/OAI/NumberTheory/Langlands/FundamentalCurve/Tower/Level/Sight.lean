module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Air
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Facing

/-!
# Vector representative target for a slot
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
variable [Points B.k] [Points.FramesAPI B.k]
variable {H : Harmonic L.ground.K} {m : Metering (L.groundKit H)}
local notation "K" => (L.groundKit H)
local notation "b" => (Kit.ord K 2)

@[expose] public section

/-- Row marks represent this leg with given squared distance. Used for
all realizations of a tube (including via legs of a paired frame). -/
def Sees (m : Metering K) (t : Tube L.Z d X) (ν : L.Z → L.Z)
    (i : Fin 2) (z : L.Z) (e : (d → GaussRat) → H → ℝ) : Prop :=
  ∀ g (φ : t.C →ₐ[B.k] (K).A b),
    X.Placed g →
    (∀ x c, (K).eval b ![x,1] (φ c) = g (t.act (ν x) c)) →
    ∃ r, Represents K b (t.p.map φ) r ∧ ∀ a v,
      dist ((m.marking b).point (r a))
        ((m.marking b).vector (Legs.single ℝ i (H.pull z v))) ^ 2 =
        z.scale * e a v

structure LiveSight (m : Metering K) (t : Tube L.Z d X)
    (e : (d → GaussRat) → H → ℝ) : Prop where
  now : Sees m t id 0 1 e
  then_ (f) : Sees m t (fun _ => f) 1 f e

def StillSight (m : Metering K) (t : Tube L.Z d X)
    (e : (d → GaussRat) → H → ℝ) : Prop :=
  ∀ ν, Sees m t ν 1 1 e

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
