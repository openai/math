module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons.VarPinned

/-!
# The flying criterion on carriers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons

open scoped Ac

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C] [Measured C]
variable [Abel N] [Measured N] [LengthComplete C]
variable {S : Stage M N C} (H : S.Horizons) (hl : S.Laws)
variable {σ : Type} [Fintype σ] {w : Ctx Noise} {E : N}
variable {r : Roster w E σ} {Z : C} (s : S.CutIn r Z)

/-- The kite on a carrier. -/
def kite (H : S.Horizons) (hl : S.Laws) (s : S.CutIn r Z) {h : M.Probe w.pos → S.Deg w E}
    (hh : ∀ x, H.Here x (h x)) :
    Kite M w.pos (Sb Z) where
  h x := H.car hl s (hh x)
  reg U := S.Regular w E (s.inc.push U)
  g U := S.g w E (s.inc.push U)
  e := S.euler r

/-- Sliding criterion for `H.Pinned hl`. -/
def Flying (H : S.Horizons) (hl : S.Laws) : Prop :=
  ∀ {σ : Type} [Fintype σ] {w E} {r : Roster w E σ}, r.Split →
  ∀ {Z : C} (s : S.CutIn r Z) {h : M.Probe w.pos → S.Deg w E} (hh : ∀ x, H.Here x (h x)),
  ∀ (A : ℝ), 0 ≤ A →
    (∀ i x, -(A * ‖x‖^2) ≤ M.eval ((r.mat i).mean M) (M.square x)) →
    (H.kite hl s hh).Flying A

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons
