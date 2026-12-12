module

public import OAI.NumberTheory.Transcendence.Arith.Galois
public import OAI.NumberTheory.Transcendence.Eff.NumberFieldDefs
public import OAI.NumberTheory.Transcendence.Eff.Tactic

/-!
# API for effective arithmetic and Galois action over qbar
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

/-- qbar is an effective field. -/
class EnumQbar : Prop where
  can : Can (enumField qbar)
attribute [effect] EnumQbar.can

/-- Tuple orbit algorithm (absolute Galois action). -/
class GQOrbit : Prop extends EnumQbar where
  orbit : Can (INPUT l : List qbar, FIND s : Finset (List qbar),
    ∀ t, t ∈ s ↔ ∃ σ : GQ, l.map σ = t)

end OAI.NumberTheory.Transcendence.Effective
