module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Calibration
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Stratified logarithmic frames

Further calibration of our convention for algebraic de Rham frames in
the third paper. Not only can they be specified on logarithmic
resolutions as in `Marked.Calibration`; conversely, after algebraic
stratification **every** such frame comes from a basis of a finite free
module of relative log hypercohomology on such a resolution; this
cohomology commutes with base change (to regular affine bases).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts

open Geo Marked Marked.LogRecipe

variable {A : Type} [CommRing A]

abbrev LH (W : Cell (SNC A)) (i : ℤ) : Type := (W.coh (Log A)).H i

/-- All degrees free. -/
def Free (W : Cell (SNC A)) : Prop := ∀ i, Module.Free A (LH W i)

/-- Finite free and commutes with base change. -/
structure Uniform (W : Cell (SNC A)) : Prop where
  finite : ∀ i, Module.Finite A (LH W i)
  free : Free W
  bc : ∀ {B : Type} [CommRing B] [IsRegularRing B] (t : A →+* B) (i : ℤ),
    IsBC t ((base W t).H i)

/-- A de Rham marking admits a logarithmic resolution endowed with
basis. “Resolution” means a cell map computing on each field fiber
(as in `Shows`); we don't require a particular type of hypercover. -/
def Witness {X : Cell (SchFT A)} {i : ℤ} {n : Type} (r : DFrame X i n) : Prop :=
  ∃ W : Cell (SNC A), Uniform W ∧
    ∃ (f : inside W ⟶ X) (b : Module.Basis n A (LH W i)),
      r.Shows f (fun j => restrictClass W (b j))

/-- On smooth strata every marking comes from log cohomology. -/
def Relative : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    {ι : Type} [Finite ι] {n : ι → Type} [∀ j, Finite (n j)]
    {X : ι → Cell (SchFT A)} {i : ι → ℤ}
    (r : ∀ j, DFrame (X j) (i j) (n j)),
    ∃ s : Stratification A, ∀ c ∈ s.parts,
      Algebra.Smooth ℚ c.R ∧
      ∀ j, Witness ((r j).restrict (Fiber.std (X j) c.incl))

end OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts
