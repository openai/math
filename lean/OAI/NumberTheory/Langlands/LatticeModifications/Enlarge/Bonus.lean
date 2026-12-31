module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.BoreBase
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Surface
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
## Applying the Bore recipe on a bonus-edge Studio
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open PIT Supply Emission Filter
open scoped Ac
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T}

variable (P) (π : (I → Tokens) → Prop)

/-- Strict full tester, in frame format. -/
abbrev strict : Frame P := .bonus P (FullTest.stock P π).book (FullTest.roll P π).live

/-- Surface gives the annual boundedness; support is by construction. -/
theorem strict_sound [FullTest.SurfaceLaw] {p s d} (h : P.x.Age P.U p s d P.F P.m)
    (a : (FullTest.stock P π).Arsenal s) :
    (strict P π).Sound := by
  refine ⟨?_, ?_⟩
  · intro x y f
    exact ((strict P π).book.go_rep f).guard (Guard.good_ofRegion _) fun i => i.2.1
  · intro x y live
    have t := FullTest.SurfaceLaw.holds P h a
    exact t.detects.bright (t.glint x y live).2

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
