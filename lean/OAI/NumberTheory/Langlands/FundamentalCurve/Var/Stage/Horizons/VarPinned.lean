module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Carrier
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.API

/-!
# Horizontal comparison room for the carrier

The exit and pin estimate, abstracted in `Pin.Room.Valid`, apply at
every horizontal realization, even with grades and extra passive
factors.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

namespace Stage.Horizons

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C] [Measured C]
variable [Abel N] [Measured N] [LengthComplete C]
variable {S : Stage M N C}
variable {σ : Type} [Fintype σ] {w : Ctx Noise} {E : N}
variable {r : Roster w E σ} {Z : C} {x : M.Probe w.pos} {h : S.Deg w E}

/-- Comparison room on a carrier for a horizontal realization. -/
def pin (H : S.Horizons) (hl : S.Laws) (s : S.CutIn r Z) (hh : H.Here x h) :
    Pin.Room M w.pos (Sb Z) where
  reg z := S.Regular w E (s.inc.push z)
  g z := S.g w E (s.inc.push z)
  x := x
  h := H.car hl s hh
  e := S.euler r (M.square x)
  D := M.a

/-- The comparison room is valid when the roster is split. -/
def Pinned (H : S.Horizons) (hl : S.Laws) : Prop :=
  ∀ {σ : Type} [Fintype σ] {w E} {r : Roster w E σ}, r.Split →
    ∀ {Z : C} (s : S.CutIn r Z) {x h} (hh : H.Here x h), (H.pin hl s hh).Valid

end Stage.Horizons
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
