module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.RouteFee
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Beam

/-!
# Routing angles to slots
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

variable {v : Tree}

def Angle.sub (t : Angle M U v) (r : w.pos → v.pos) : Angle M U w :=
  ⟨t.toDrift.sub r,t.p ∘ r,t.follows.sub r⟩

lemma still_sub (s : Phase M v) (r : w.pos → v.pos) : (still U s).sub r = still U (w := w) (s ∘ r) :=
  rfl

namespace Camera
variable (a : Camera U Λ H)

lemma aim_sub (t : Angle M U v) (r : w.pos → v.pos) (i)
    (f : a.slot w i → a.slot v i)
    (keys_eq : ∀ k, keys (a.row i).s v (f k) = Prod.map r id (keys (a.row i).s w k))
    (A : Test v.channel) :
    a.aim ((t.sub (w := w) r).beam) (Studio.along r A) i =
      (a.aim t.beam A i).submatrix f f := by
  refine cutback_focus (Prod.map r id) _ _ _ ?_ _
  intro x
  funext k
  change signal _ _ _ ((t.toDrift.sub r).probe i _) k = signal _ _ _ _ (f k)
  simp only [signal]
  rw [keys_eq]; rfl

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
