module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizontal

/-!
# Carrier intervals of the variation stage
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

namespace Stage

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C] [Measured C]
variable (S : Stage M N C)
variable {ι : Type} [Fintype ι] {w : Ctx Noise} {E : N}

/-- Presentation of the carrier as an object. -/
structure CutIn (r : Roster w E ι) (Z : C) where
  inc : Mor Z (S.room w E)
  monic : inc.Monic
  range : inc.range = S.carrier r

variable {r : Roster w E ι} {Z : C}

/-- Restrict degree to a carrier. -/
def CutIn.grade {S : Stage M N C} (s : S.CutIn r Z) (h : S.Deg w E)
    (ht : h (S.carrier r) ≠ ⊥) : Degree (Sb Z) where
  toFun u := h (s.inc.push u)
  bot := by simp
  top_ne_bot := by rwa [Mor.push_top, s.range]
  bounded := h.bounded.imp fun _ h _ => h _
  supermod u v := by
    simp only [Mor.push_sup, s.monic.push_inf]
    exact h.supermod ..
  usc := h.usc.comp s.inc.continuous_push

variable {S} [Abel N] [Measured N]
variable (hl : S.Laws)
include hl

lemma Laws.regular_carrier (r : Roster w E ι) : S.Regular w E (S.carrier r) := by
  classical
  unfold carrier
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using hl.regular_bot w E
  | insert i s hi ih =>
    rw [Finset.sup_insert]
    exact hl.regular_sup (hl.regular_sector ..) ih

lemma Laws.d_bot (X : M.Sq w.pos) : S.d X (⊥ : Sb (S.room w E)) = 0 := by
  rw [d, hl.g_bot]
  simp [ModeAlg.eval]

variable [LengthComplete C] {x : M.Probe w.pos} {h : S.Deg w E}

variable (H : S.Horizons)

omit hl [Abel N] [Measured N] in
lemma Horizons.finite
    (hh : H.Here x h) {U} (hU : S.Regular w E U) : h U ≠ ⊥ := by
  rw [H.agree hh hU]
  exact EReal.coe_ne_bot _

variable (s : S.CutIn r Z)

/-- Restricted horizontal degree. -/
def Horizons.car (hh : H.Here x h) : Degree (Sb Z) :=
  s.grade h (H.finite hh (hl.regular_carrier r))

lemma Horizons.car_apply (hh : H.Here x h) (u : Sb Z) :
    H.car hl s hh u = h (s.inc.push u) := rfl

end Stage
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
