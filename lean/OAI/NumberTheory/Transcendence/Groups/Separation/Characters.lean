module

public import OAI.NumberTheory.Transcendence.Groups.Separation.Trace
import OAI.NumberTheory.Transcendence.Groups.Representation.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.DirectSum.LinearMap

/-!
# Character tests and traces with insertion

Over ℂ, ordinary characters separate all pairs separated by the more
general tests with insertion: restrict representations to generalized
eigenspaces of the insertions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set

variable {n : Type} [DecidableEq n] [Fintype n]
  {G : Subgroup (GL n ℂ)}

namespace Separation

/-- All regular characters agree at these elements. -/
def SameCharacter (x y : G) : Prop :=
  ∀ (m : FI) (ρ : G →* GL m ℂ),
    Regular ρ → (ρ x).val.trace = (ρ y).val.trace

section
variable {x y : G} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ G V}

private lemma SameCharacter.trace (h : SameCharacter x y) (hr : CoeffRegular ρ) :
    LinearMap.trace ℂ V (ρ x) = LinearMap.trace ℂ V (ρ y) := by
  let b := Module.finBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b]
  exact h (.of _) _ (hr.regular_repMatrix b)

private lemma SameCharacter.trace_mul (h : SameCharacter x y) (hr : CoeffRegular ρ)
    {f : Module.End ℂ V} (hf : ∀ g, Commute f (ρ g)) :
    LinearMap.trace ℂ V (ρ x * f) = LinearMap.trace ℂ V (ρ y * f) := by
  rw [← sub_eq_zero, ← map_sub, ← sub_mul]
  refine LinearMap.trace_comp_eq_zero_of_commute_of_trace_restrict_eq_zero
    ((hf x).sub_right (hf y)) (Module.End.iSup_maxGenEigenspace_eq_top f) (fun μ => ?_)
  have hs : RepStable ρ (f.maxGenEigenspace μ) :=
    fun g => Module.End.mapsTo_maxGenEigenspace_of_comm (hf g) μ
  rw [← LinearMap.restrict_sub (hs x) (hs y), map_sub, sub_eq_zero]
  exact h.trace (hr.sub _ hs)
end

lemma SameCharacter.value_eq {x y : G} (h : SameCharacter x y)
    {K : Type} [Field K] [Algebra K ℂ] (t : ClassTest K G) :
    t.value x = t.value y := by
  rw [ClassTest.value, ClassTest.value, ← trace_toLin'_eq, ← trace_toLin'_eq,
    toLin'_mul, toLin'_mul]
  exact h.trace_mul t.regular.coeff_toRep
    (f := toLin' t.C) (fun g => (t.bimodule g).symm.map toLinAlgEquiv')

lemma sameCharacter_iff_tests (x y : G) :
    SameCharacter x y ↔ ∀ t : ClassTest ℂ G, t.value x = t.value y := by
  refine ⟨fun h => h.value_eq, fun h m ρ hr => ?_⟩
  have e : ((ρ x).val * 1).trace = ((ρ y).val * 1).trace :=
    h (.ofCharacter ρ hr (rationalOn_complex _))
  simpa using e

lemma exists_sameCharacter_tests (G : Subgroup (GL n ℂ)) :
    ∃ (ι : FI) (m : ι → FI) (ρ : ∀ i, G →* GL (m i) ℂ),
      (∀ i, Regular (ρ i)) ∧
      ∀ x y, (∀ i, (ρ i x).val.trace = (ρ i y).val.trace) ↔ SameCharacter x y := by
  let I := Σ m : FI, {ρ : G →* GL m ℂ // Regular ρ}
  obtain ⟨n, f, hf⟩ := exists_finite_regular_tests fun i : I =>
    i.2.property.units_val.matrix_trace
  refine ⟨.of (Fin n), fun i => (f i).1, fun i => (f i).2.val,
    fun i => (f i).2.property, fun x y => (hf x y).trans ?_⟩
  exact ⟨fun h m ρ hr => h ⟨m, ρ, hr⟩, fun h i => h _ _ i.2.property⟩

end Separation
end OAI.NumberTheory.Transcendence.Groups
