module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Mode
public import OAI.Analysis.Langlands.FourierDefs

/-!
# Sample arrays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands MeasureTheory.Langlands

open ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate

variable {L : Lab}


abbrev Spot (L : Lab) := Mode L × ℝ
abbrev Tiles (L : Lab) := Spot L → L.G → ℂ

def tileMul (Y Z : Tiles L) : Tiles L := fun p => fuse (Y p) (Z p)

def dot (f g : L.G → ℂ) : ℂ := ∫ x, conj (f x) * g x ∂haarProb L.G

def sq (f : L.G → ℂ) : ℝ := ∫ x, ‖f x‖ ^ 2 ∂haarProb L.G

def hat (F : TimeGroup L.G → ℂ) (t : ℝ) (g : L.G) : ℂ :=
  angFT (fun x => F (ofAdd x,g)) t

def tiles (F : TimeGroup L.G → ℂ) : Tiles L :=
  fun p => p.1.proj (hat F p.2)

def charge (m : Spot L → ℝ) (Y : Tiles L) : ℝ≥0∞ :=
  ∑' p, ENNReal.ofReal (m p * sq (Y p))

def cmass (M : Mode L → Measure ℝ) (p : Spot L) : ℝ :=
  (M p.1).real {p.2} / (4 * π)

def tint {α : Sort*} (f : α → ℝ) : α → ℂ := fun x => f x

structure TileSet (Y : Tiles L) : Prop where
  finite : (support Y).Finite
  slot (p : Spot L) : p.1.Slot (Y p)
  reflect {i j : Mode L} (h : j.unit = star i.unit) (t) :
    Y (j,-t) = star (Y (i,t))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
