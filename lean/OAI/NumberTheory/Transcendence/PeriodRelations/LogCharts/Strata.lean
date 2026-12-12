module

public import OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts.Frames
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Fiber
public import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Semantics

/-!
# Smooth strata supporting markings

A further availability result for the conventions of Paper 3 §setup-markings.
On further algebraic stratification we can have:

* Cells with Betti *local systems*, restrictions from contractible probes
  as in `PeriodRelations.Tame.Semantics`;
* weight filtration (on rational Betti cohomology) a sub-local-system;
* regular frames of the steps of the Hodge and weight filtrations in
  de Rham markings;
* log background for the de Rham frames as in `LogCharts.Spec`.

This calibrated convention does not change the markings: it proves that
after refinement our markings themselves have this interpretation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts

open AlgebraicGeometry CategoryTheory
open Marked Tame.Semantics Matrix

variable {A : Type} [CommRing A]

/-- A family of weight subspaces of rational Betti cohomology on a cell. -/
abbrev Family (X : Cell (SchFT A)) (i : ℤ) :=
  ∀ s : Points A, ℤ → Submodule ℚ (X.HB s ℚ i)

structure Betti (X : Cell (SchFT A)) (i : ℤ) : Prop where
  good : Good X Set.univ
  weight : ∃ W : Family X i,
    -- Actual W, computed on any realization of the fiber.
    (∀ {k : Type} [Field k] (s : k →+* ℂ) {t : A →+* k} (x : Fiber X t)
      a (e : (Sp.map t).pt (Sp.pt s) = a) w v,
      x.π.pullB ℚ i e v ∈ x.cell.W s ℚ i w ↔ v ∈ W a w) ∧
    -- Horizontal.
    (∀ (T : Type) [TopologicalSpace T] [ContractibleSpace T]
      (f : C(T, Points A)) (t t' : T) w (z : X.probeB f ℚ i),
      X.evB ℚ i f t rfl z ∈ W (f t) w ↔
      X.evB ℚ i f t' rfl z ∈ W (f t') w)

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Basis change, some of whose columns are singled out. -/
structure Window (A : Type) [CommRing A] (n : Type) [DecidableEq n] [Fintype n] where
  change : GL n A
  selected : Set n

def Window.span (w : Window A n) (t : A →+* ℂ) : Submodule ℂ (n → ℂ) :=
  Submodule.span ℂ (Set.image ((GeneralLinearGroup.map t w.change).val.col) w.selected)

variable {X : Cell (SchFT A)} {i : ℤ}

/-- Actual filtration steps, given even by (regularly varying)
subtuples of bases in de Rham markings. The bases need not be the
same ones for different steps. -/
def Windows (r : Frame X i n) : Prop :=
  ∃ w f : ℤ → Window A n,
    ∀ {k : Type} [Field k] (s : k →+* ℂ) {t : A →+* k} (x : Fiber X t) (j : ℤ),
      let h := r.frames s x
      (h.W j).map h.period.val.mulVecLin = (w j).span (s.comp t) ∧
      (h.F j).map h.period.val.mulVecLin = (f j).span (s.comp t)

structure Backing (r : Frame X i n) : Prop where
  betti : Betti X i
  windows : Windows r
  log : Witness r.toDFrame

/-- The upgrade to smooth strata applies to *any* finite list of
markings. Even as other refinements are made, provided smoothness. -/
structure Background : Prop where
  refine {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    {ι : Type} [Finite ι] {n : ι → Type} [∀ j, DecidableEq (n j)] [∀ j, Fintype (n j)]
    {X : ι → Cell (SchFT A)} {i : ι → ℤ}
    (r : ∀ j, Frame (X j) (i j) (n j)) :
    ∃ s : Stratification A, ∀ c ∈ s.parts,
      Algebra.Smooth ℚ c.R ∧
      ∀ {B : Type} [CommRing B] [Algebra ℚ B] [Algebra.FiniteType ℚ B]
        [Algebra.Smooth ℚ B] (t : c.R →+* B) {u : A →+* B},
        t.comp c.incl = u → ∀ j (x : Fiber (X j) u), Backing ((r j).restrict x)

  neighborhoods (A : Type) [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A] :
    StronglyLocallyContractibleSpace (Points A)

end OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts
