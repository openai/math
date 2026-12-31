module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Tower interface

An analytic tower over a closed set `S` of (classical) points, with descent of finite
orbits in the form of a monic polynomial with Laurent-polynomial coefficients.
Only classical fibers are used. Applications are to a disc avoiding zero or a closed
annulus over `Cp`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

structure Tower (C : Type) [NormedField C] (S : Set C) where
  X : Type
  [uniform : UniformSpace X]
  [t2 : T2Space X]
  proj : X → C
  proj_range : Set.range proj = S
  proper : IsProperMap proj
  R : Subalgebra C (X → C)
  proj_mem : proj ∈ R
  bdd {f : X → C} : f ∈ R → ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M
  uc {f : X → C} : f ∈ R → UniformContinuous f
  closed {f : X → C} : (∀ ε : ℝ, 0 < ε → ∃ g ∈ R, ∀ x, ‖f x - g x‖ ≤ ε) → f ∈ R
  orbit {f : X → C} : f ∈ R → ∀ ε : ℝ, 0 < ε → ∃ g : X → C, (∀ x, ‖f x - g x‖ ≤ ε) ∧
    ∃ q : C → Polynomial C,
      (∀ i, ∃ (n : ℕ) (P : Polynomial C), ∀ z ∈ S, (q z).coeff i = P.eval z / z ^ n) ∧
      ∃ d, ∀ z ∈ S, (q z).Monic ∧ (q z).natDegree = d ∧
        ∀ a, (q z).eval a = 0 ↔ ∃ x, proj x = z ∧ g x = a

attribute [instance] Tower.uniform Tower.t2

variable {C : Type} [NormedField C] {S : Set C}

theorem Tower.projects (T : Tower C S) (x : T.X) : T.proj x ∈ S :=
  Set.ext_iff.mp T.proj_range _ |>.mp ⟨x, rfl⟩

theorem Tower.const_mem (T : Tower C S) (c : C) : (fun _ => c) ∈ T.R := T.R.algebraMap_mem c

end OAI.NumberTheory.Langlands
