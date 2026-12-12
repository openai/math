module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Curves
public import OAI.NumberTheory.ABC.Witt.Weight

/-!
# Coordinates and weights on the normal-form space

A slot specifies a Witt-vector coordinate on an upper
triangular entry, limited by that entry's jump (not step).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open OAI.NumberTheory.ABC.Decoder (Root)

variable {d s : ℕ} {B : Shape d s}

/-- Coordinate of normal-form space. -/
@[ext] structure Slot (B : Shape d s) where
  root : Root d
  idx : Fin s
  lt : idx.val < B.jump root
  deriving DecidableEq

instance : Fintype (Slot B) := Fintype.ofInjective
  (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- Slot on the central entry. -/
def Slot.central (B : Shape d s) [NeZero d] (j : Fin s) : Slot B :=
  ⟨Root.top d, j, by simp⟩

/-- Weight used to measure orders of jets. -/
def smallWt (p : ℕ) (v : Slot B) : ℝ :=
  (p : ℝ)^v.idx.val

/-- Weight used to measure degrees. -/
def carnot (p : ℕ) (v : Slot B) : ℝ :=
  v.root.step * smallWt p v

/-- Monomial basis of the space dual to the decoder's ambient space. -/
abbrev Ambient (p : ℕ) (B : Shape d s) (q : ℕ) :=
  {m : Slot B →₀ ℕ // Finsupp.weight (carnot p) m ≤ 4 * (d:ℝ)^2 * q * (p:ℝ)^(s-1)}

/-- Indices for low jets and monomial test functionals. -/
abbrev Aperture (p : ℕ) (B : Shape d s) (q : ℕ) (a : ℝ) :=
  {m : Slot B →₀ ℕ // Finsupp.weight (smallWt p) m ≤ a * q * (p:ℝ)^(s-1)}

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
