module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Pattern

/-!
# FolioSleeve billing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

/-- Width scale on this design. -/
def scale (d : Draft) : ℝ := amp (Easel.dials d)

/-- Rescaled ordinary width. -/
def breadth (d : Draft) (X : Badges) (c : Col) : ℝ := scale d * X.width c

/-- Absolute width of ordinary badges. -/
def size (d : Draft) (X : Badges) : ℝ := ∑ x ∈ X, scale d * x.q

namespace Scheme

variable (S : Scheme) (d : Draft)

/-- MS net, in rescaled units. -/
def net (A : Tokens) (c : Col) : ℝ :=
  breadth d (S.base d A) c - ∑ Y ∈ S.dust d A, breadth d Y c / S.arity Y

/-- Sum of squares of the ordinary widths of the dust increments,
at one color. -/
def variance (A : Tokens) (c : Col) : ℝ :=
  ∑ Y ∈ S.dust d A, (breadth d Y c)^2

/-- Bill for all chips: total absolute width, either gross (pay
the whole increment) or charging dust at effective negative widths. -/
def cost (gross : Bool) (A : Tokens) : ℝ :=
  size d (S.base d A) + ∑ Y ∈ S.dust d A, if gross then size d Y else size d Y / S.arity Y

/-- Per-token bill for bright words. The companion groups contribute
1 per color. -/
def tab (gross : Bool) (t : Token) : ℝ :=
  match t.kind with
  | .dust F => F.card * (1 + 2 * if gross then (S.fan t.slot : ℝ) else 1)
  | _ => scale d * t.fee₀

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
