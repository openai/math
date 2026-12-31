module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.WP

/-!
# Instruments in good working order

Given lamp holders, the arithmetic desk at a fixed window width W.
Scale chosen so that an economic depth of W matches exactly the annual
width.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Filter

variable {I : Type} {M : Machine I} {L : Lamps M}

abbrev desk (U : UFrame I) (h : Holders L) (W : ℝ) : Desk I where
  U := U
  yr := h.gears
  scale i := (h i).width / W

variable (U : UFrame I) (h : Holders L) (W : ℝ)

/-- Wire using an actual word. -/
abbrev word (A : I → Supply.Tokens) (u : I → ℝ) : Cord (desk U h W) where
  wire i := M.V i (A i)
  unit := u

structure Live {B : Bench} {p : Lamp B} (s : Holder p) : Prop extends s.Valid where
  sal {X : B.N} (a : s.c.Cut X) : s.sal a
  alpha : s.alpha s.width = p.τ

structure Instruments : Prop where
  pos : 0 < W
  live : ∀ᶠ i in U.f, Live (h i)
  ready : (desk U h W).Open

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
