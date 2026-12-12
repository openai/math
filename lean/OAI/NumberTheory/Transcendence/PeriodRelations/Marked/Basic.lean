module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Template
public import OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.Basic

/-!
# Internal polytime task: given a basic space

`Basic Y` on a full system `Y` over a number field `K`: given it
by a fixed-family recipe and a point, in integral Betti and algebraic
de Rham markings (see `Template`).

"Fixed" in PT proofs: supply the template as static data; point
as ordinary data. Compose **dynamically**, exploiting plot semantics
(preprocessing available on a finite menu).

The type of indices `n` of the given system is itself static. Often the
caller also has operations on its own encoding of indices (`StaticFin`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open Polytime

variable {K : IntermediateField ℚ ℂ}
variable (A : Type) [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]

theorem axesEx :
    ∃ w : Σ d, Fin d → A, Algebra.adjoin ℚ (Set.range w.2) = ⊤ := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := ℚ) (A := A)
  let e := (Fintype.equivFin s).symm
  refine ⟨⟨_, Subtype.val ∘ e⟩, ?_⟩
  change Algebra.adjoin ℚ (Set.range (Subtype.val ∘ e)) = ⊤
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  exact hs

def arity : ℕ := (axesEx A).choose.1

def axes : Fin (arity A) → A := (axesEx A).choose.2

lemma axes_gen : Algebra.adjoin ℚ (Set.range (axes A)) = ⊤ :=
  (axesEx A).choose_spec

variable {A}

/-- Data for a point over a known number field: field and coordinates. -/
def Dot (t : A →+* K) : PTask wₚ :=
  Get K ⋏ₚ Get (fun i => t (axes A i))

abbrev basicShape := sₚ ⊗ₚ sₚ ⊗ₚ sₚ ⊗ₚ wₚ

/-- Data of a basic system, with marking.

Applications assume `[NumberField K]`. -/
def Basic {n : Type} [DecidableEq n] [Fintype n] (Y : MumfordTate.Sys K n) :
    PTask basicShape :=
  SOMEP (B : BaseQ) (T : Template B n) (t : B →+* K),
    Ensure (Y = T.eval t) <|
      StaticHigh n ∧ₚ StaticHigh B ∧ₚ StaticHigh T ∧ₚ Dot t

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
