module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Loose
public import OAI.NumberTheory.Langlands.LatticeModifications.LooseSeed

/-!
# Enlarging loose full tester readings on loose seeds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open PIT Supply Emission Filter
open scoped Ac
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T}

variable (P) (π : (I → Tokens) → Prop)

/-- Loose full tester and loose seeds, in frame format. -/
abbrev wide : Frame P where
  book := (FullTest.stock P π).bookL
  seed := P.seedL
  live := (FullTest.rollLL P π).live
  grain x := x.val
  shoot f := f.shoot
  width f := f.width
  supports f := f.supports

theorem wide_abundant : (wide P π).Abundant :=
  fun f w h => ⟨⟨f,w,h⟩,rfl⟩

/-- Wide bore stamp. -/
abbrev wideBore (b : Boosts P) : Stamp (FullTest.studioLL P π) := (wide P π).bore b

theorem wide_sound {s} (h : FullTest.PairLL P s π) : (wide P π).Sound where
  uses f := (loose_sound P π h.pair).uses f
  bounded x y := h.fit x y

theorem wideGood [FullTest.PaintLawLL] (b : Boosts P)
    {p s d} (h : P.x.Age P.U p s d P.F P.m)
    (a : (FullTest.stock P π).Arsenal s) :
    (wideBore P π b).Good 1 :=
  (wide P π).good b ⟨_,_,_,h⟩ (wide_sound P π ((FullTest.PaintLawLL.launch P h).2 π a))

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
