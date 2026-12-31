module

public import OAI.NumberTheory.Langlands.WeaveSG
public import OAI.NumberTheory.Langlands.SGBasic
public import OAI.NumberTheory.Langlands.CTensor
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Printing physical labels in formal lattices

Interface for a single scalar fiber.
The realization is in Cell of the base form, total units; all physical
labels have generic length one.

Tensor and gate compatibility are expressed after projection to CForm in
order to avoid casts. This projection is injective.

Given velocity machinery (see `Vocal.VocalScore`), these data produce the generic
cuts with the law `Vox.RankLaw`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac
open EN Lab ProbabilityTheory

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] {K : LabelKit}

namespace KitRep

variable (R : KitRep K (FB C))

abbrev fiber : KitRep K (FG C) := R.seq (genT C).core

abbrev base (A : Lab K) : LForm (R.fiber.wire A) := LForm.base (R.wire A)

abbrev space (A : Lab K) := (R.base A).Cell

lemma fiber_gate {A B : Lab K} (g : Gate A B) :
    R.fiber.gate g = (gen C).iso (R.gate g) := rfl

lemma fiber_tensIso (A B : Lab K) :
    R.fiber.tensIso A B = (gen C).iso (R.tensIso A B) := by
  apply IsoA.ext
  exact Mor.aid_seq ((gen C).iso (R.tensIso A B)).hom

end KitRep

structure Vocal (R : KitRep K (FB C)) (G : Geo K) where
  draw {A : Lab K} : State G A → R.space A

namespace Vocal

variable {R : KitRep K (FB C)} {G : Geo K}

structure Good (V : Vocal R G) : Prop where
  length (A : Lab K) : len (FG C) (R.fiber.wire A) = 1
  isometry (A : Lab K) : Isometry (V.draw (A := A))
  cold (A : Lab K) : V.draw (0 : State G A) = 0
  disp {A} (x y : State G A) :
    displacement (V.draw x) (V.draw y) = gaussianReal 0 ((dist x y)^2).toNNReal
  gate {A B} (g : Gate A B) (x : State G A) :
    (V.draw (push g x)).val = CForm.reframe (R.fiber.gate g) (V.draw x).val
  tens {A B} (x : State G A) (y : State G B) :
    (V.draw (x ⊗ₑ y)).val =
      CForm.reframe (R.fiber.tensIso A B) (CForm.tensor (V.draw x).val (V.draw y).val)

end Vocal
end OAI.NumberTheory.Langlands.LatticeModifications
