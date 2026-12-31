module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Frame.TwinFrame
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LoosePaint
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
# Enlarging loose full tester readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open PIT Supply Emission Filter
open scoped Ac
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T}

variable (P) (π : (I → Tokens) → Prop)

/-- Loose full tester (on the same seeds as for strict), in frame format. -/
abbrev loose : Frame P := .bonus P (FullTest.stock P π).bookL (FullTest.rollL P π).live

theorem loose_abundant : (loose P π).Abundant :=
  Frame.abundant_bonus _ _

/-- Loose bore stamp. -/
abbrev looseBore (b : Boosts P) : Stamp (FullTest.studioL P π) := (loose P π).bore b

theorem loose_sound {s} (h : FullTest.PairL P s π) : (loose P π).Sound where
  uses f := ((loose P π).book.go_rep f).guard (Guard.good_ofRegion _) fun i => i.2.1
  bounded x y := h.fit x y

theorem looseGood [FullTest.PaintLawL] (b : Boosts P)
    {p s d} (h : P.x.Age P.U p s d P.F P.m)
    (a : (FullTest.stock P π).Arsenal s) :
    (looseBore P π b).Good 1 :=
  (loose P π).good b ⟨_,_,_,h⟩ (loose_sound P π (FullTest.PaintLawL.armed P h a))

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
