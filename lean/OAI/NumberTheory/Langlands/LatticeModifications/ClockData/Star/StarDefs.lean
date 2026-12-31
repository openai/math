module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.BracketDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Token

/-!
# Stars of colors

A spanning palette near a central color. One-sided perturbations suffice; use
relative step δ. Names arbitrary naturals, injectively labeling the colors.
This gives both projective spanning near the central length and linear spanning.
Barycentric polarization = central length × a constant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

variable {Leg : Type} (c : ClockData Leg)

/-- Star data independent of the central color. -/
@[ext]
structure Star where
  δ : ℚ
  pos : 0 < δ
  name : Option c.Jump ↪ ℕ

namespace Star

variable {c} (s : c.Star)

/-- Central name. -/
def hub : ℕ := s.name none

/-- Color by index. -/
def color (t : c.Color) : Option c.Jump → c.Color
  | none => t
  | some j => c.neighbor t s.δ j

/-- Decode a name (default center outside). -/
def idx (n : ℕ) : Option c.Jump := by
  classical
  exact if h : ∃ k, s.name k = n then h.choose else none

/-- Color by name. -/
def nameColor (t : c.Color) (n : ℕ) : c.Color := s.color t (s.idx n)

variable [Fintype Leg]

/-- Names used. -/
def names : Finset ℕ := Finset.univ.map s.name

/-- Unary face at a slot. -/
def face (i : ℕ) : Supply.Face := s.names.image (i, ·)

/-- Length factor at barycenter (all coordinates 1). -/
def scale : ℚ := Fintype.card c.Jump + 1 + s.δ

end Star

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
