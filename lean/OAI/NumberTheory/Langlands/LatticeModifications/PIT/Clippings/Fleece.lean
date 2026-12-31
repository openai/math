module

public import OAI.NumberTheory.Langlands.FjordSticker
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneRetake

/-!
# Unit sparse clips
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings

open Supply Filter ArithmeticShtukas Cart

variable {I J D : Type} {U : UFrame I} {S : I → Type} {M : Machine J}
  {p : ∀ i, S i → J}

variable (c : Clippings U M p)

/-- A flat unit-sparse vertex with eligible row widths. -/
structure Pin where
  v : Cart.Sparse c.flat
  w : I → Col → ℚ
  eligible : c.Eligible (v.val.root M) w

abbrev Pin.clip {c} (P : Pin (U := U) (M := M) (p := p) c) : c.Clip :=
  ⟨_, P.v.property, P.w, P.eligible⟩

abbrev pins : Grove M where
  hedge := c.flat
  V := c.Pin
  grain P := P.v.val.root M

variable [AddCommGroup D] (eff : D → Prop)

abbrev feed : (c.pins.seeds eff).Map (c.grove.seeds eff) :=
  (show c.pins.graph.Map c.grove.graph from ⟨Pin.clip, fun f => f⟩).box (.id _)

abbrev seed := (c.feed eff).comp (c.forget eff)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings
