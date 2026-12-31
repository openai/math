module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Good

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {ι B : Type} [AddCommGroup B] {M : Lab finiteKit} {D : ALab finiteKit}
variable {H : Geo finiteKit}

/-- Common hypotheses for a real compression. Additionally assume
`[Fintype ι]`, `[Finite B]`. -/
structure OK (w : ℝ) (m : Msg ι B M) (J : Mark ι B D) (T : ℝ) (x : State H D.lab) : Prop where
  good : Good H w
  msg : m.Valid
  mark : J.Valid
  caps : Caps D x 0 T

variable {w : ℝ} {m : Msg ι B M} {J : Mark ι B D} {T : ℝ} {x : State H D.lab}

theorem OK.pos (h : OK w m J T x) : 0 < w := h.good.pos
theorem OK.nonneg (h : OK w m J T x) : 0 ≤ T := h.caps.le

/-- Positive dimension overhead, d+1. -/
def dimCost (ι : Type) : ℝ := Nat.card ι + 1

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
