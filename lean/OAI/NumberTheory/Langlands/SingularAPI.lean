module

public import OAI.NumberTheory.Langlands.BF.Singular
public import OAI.NumberTheory.Langlands.BFTensor
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# API: singular numbers of a bounded local morphism

`[BFSingAPI C]` for a local category C; names exported in `BF`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BF

open CategoryTheory.Langlands Probability.Langlands

open MeasureTheory
open scoped Ac

section
variable {C : Ac} [Abel C] [Tau C] (ℓ : Length C ℝ)
variable {X Y : BF C}

abbrev singCall (f : Mor X Y) := callPayoff (singLaw ℓ f)

end

class BFSingAPI (C : Ac) [Abel C] [TauDepth C] : Prop where
  isSingLaw (ℓ : Length C ℝ) {A B : FB C} (f : Mor (bd C A) (bd C B)) :
    IsSingLaw ℓ f (singLaw ℓ f)
  singCall_bd (ℓ : Length C ℝ) {A B : FB C} (f : Mor A B) (t) :
    singCall ℓ ((bd C).map f) t = ℓ.rk ((win (-t)).map f)
  singCall_eq_zero_iff (ℓ : Length C ℝ) {X Y : BF C} (f : Mor X Y) (t) :
    singCall ℓ f t = 0 ↔ singLaw ℓ f (Set.Ioi t) = 0
  singCall_add (ℓ : Length C ℝ) {X Y : BF C} (f g : Mor X Y) (t) :
    singCall ℓ (f+g) t ≤ singCall ℓ f t + singCall ℓ g t
  singCall_seq (ℓ : Length C ℝ) {X Y Z : BF C} (f : Mor X Y) (g : Mor Y Z) (t u) :
    singCall ℓ (f ≫ₐ g) (t+u) ≤ singCall ℓ f t + singCall ℓ g u
  singCall_shift (ℓ : Length C ℝ) {X Y : BF C} (f : Mor X Y) (s t) :
    singCall ℓ (f ≫ₐ (tauIso s _).hom) t = singCall ℓ f (t+s)
  singLaw_zero (ℓ : Length C ℝ) (X Y : BF C) :
    singLaw ℓ (0 : Mor X Y) = 0
  singLaw_aid (ℓ : Length C ℝ) (X : BF C) :
    singLaw ℓ (aid X) = ENNReal.ofReal (ℓ (win 1 (rep X))) • Measure.dirac 0
  singLaw_mass_le (ℓ : Length C ℝ) {X Y Z : BF C} (f : Mor X Y) (g : Mor Y Z) :
    (singLaw ℓ (f ≫ₐ g)).real Set.univ ≤ ℓ (win 1 (rep Y))
  singLaw_neg (ℓ : Length C ℝ) {X Y : BF C} (f : Mor X Y) :
    singLaw ℓ (-f) = singLaw ℓ f
  bound_iff_singCall [Measured C] [LocalCore C] {A B : FB C}
      (f : Mor (bd C A) (bd C B)) (t) :
    Bound f t ↔ ∀ e, singCall (evlen e) f t = 0
  singLaw_tensor [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
      (e : Eval C) {X Y W Z : BF C} (f : Mor X Y) (g : Mor W Z) :
    singLaw (evlen e) (f ⊗ₐ g) = singLaw (evlen e) f ∗ singLaw (evlen e) g

export BFSingAPI
  (isSingLaw singCall_bd singCall_eq_zero_iff singCall_add singCall_seq singCall_shift
    singLaw_zero singLaw_aid singLaw_mass_le singLaw_neg bound_iff_singCall singLaw_tensor)

end OAI.NumberTheory.Langlands.BF

namespace OAI.NumberTheory.Langlands
export BF (BFSingAPI)
end OAI.NumberTheory.Langlands
