module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Marking
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Budget
public import OAI.NumberTheory.Langlands.Hub
public import OAI.NumberTheory.Langlands.GField.Restrict

/-!
# Arithmetic input at one width

Package of modulation and marking. A mask and finite level are supplied
later.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticGeometry.Langlands

open LinearAlgebra.Langlands.MatrixTape Probe

/-- Glimmer of an arithmetic test at a hub. -/
structure Glimmer (D : Hub) where
  J : OpenSubgroup (AbsGal ℚ)
  m : Modulation J
  ℓ : ℕ
  [prime : Fact ℓ.Prime]
  I : Type
  [fintype : Fintype I]
  d : I → ℕ
  mark : J → Marker (Shape d) D.K
  k : ℕ
  sharp : Bool

namespace Glimmer

attribute [instance] prime fintype

variable {D : Hub} (b : Glimmer D)

abbrev tag (n : ℕ) (g : b.J) : Marker.Tag (Shape b.d) (D.W n) :=
  (b.mark g).tag n

abbrev dose (g : b.J) (x : ℝ) : ℝ := b.m.a x * |b.m.b g|

structure Valid [Annuli.Pricer] : Prop where
  good : b.m.Good b.ℓ
  marking : Marking.Valid b.mark b.m b.ℓ b.k b.sharp

abbrev budget : ℝ := b.m.budget b.k b.sharp

/-- Mask normalization + amplitude and tag descend at this width. -/
structure Descends (maskF F : GField) (n : ℕ) : Prop where
  mask (g) : maskF.proj g = 1 ↔ g ∈ b.J
  index : maskF.d = b.J.toSubgroup.index
  amp {g h : b.J} : F.proj g = F.proj h → b.m.b g = b.m.b h
  tag {g h : b.J} : F.proj g = F.proj h → b.tag n g = b.tag n h

end Glimmer
end OAI.NumberTheory.Langlands.GaloisReciprocity
