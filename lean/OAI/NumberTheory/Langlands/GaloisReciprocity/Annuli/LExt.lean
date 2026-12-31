module

public import OAI.NumberTheory.Langlands.AbsGal.Abs
public import OAI.NumberTheory.Langlands.QpBar
public import OAI.NumberTheory.Langlands.PadicLocalField

/-!
# Local extensions for the P8 price estimate

Depths in units v_p.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli

/-- Finite Galois local extension. -/
abbrev LExt (p : ℕ) [Fact p.Prime] := FiniteGaloisIntermediateField ℚ_[p] (QpBar p)

/-- Strict right cutoff group, absolute. -/
abbrev cut (p : ℕ) [Fact p.Prime] (c : ℝ) := AbsGal.upperPlus ℚ_[p] (c - 1)

namespace LExt

variable {p : ℕ} [Fact p.Prime] (K : LExt p)

abbrev G := Gal(K/ℚ_[p])

abbrev proj : Gp p →* K.G := AlgEquiv.restrictNormalHom K

abbrev tail (c : ℝ) : Subgroup K.G := Ram.upperPlus ℚ_[p] K (c - 1)

abbrev ht (c : ℝ) := Ram.height ℚ_[p] K c

def tax (c : ℝ) := Nat.card (K.tail c) * K.ht c

abbrev contact : K.G → ℝ := Ram.contactR (K := ℚ_[p]) (L := K)

def touch (i j : K.G) := K.contact (i⁻¹ * j)

def row (c : ℝ) := ∑ᶠ i : K.tail c, K.contact i.val

/-- Different exponent divided by ramification index. -/
def diff := ∑ᶠ i : K.G, K.contact i

structure Small (H c δ : ℝ) : Prop where
  top : K.tail H = ⊥
  tiny : K.ht H ≤ δ
  tax : K.tax c ≤ δ

structure Cluster (c : ℝ) {I : Type} (g : I → Gp p) : Prop where
  cut : ∀ i, g i ∈ cut p c
  inj : Function.Injective (K.proj ∘ g)
  range : Set.range (K.proj ∘ g) = ↑(K.tail c)

end LExt

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli
