module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Projection

/-!
# Singleton stand
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open Crystal

variable {k : ℕ} {v : I → Venue l y}

abbrev Ax (S : FieldSetup F) := S.clock.Osc

abbrev Dance (S : FieldSetup F) := Ax S → ℝ

def solo (k : ℕ) (x : Dance S) : Depth S {k} :=
  fun i => x i.2

abbrev one (k : ℕ) : ({k} : Finset ℕ) := ⟨k, by simp⟩

def only (x : Depth S {k}) : Dance S :=
  Function.curry x (one k)

@[simp] lemma only_solo (x : Dance S) : only (solo k x) = x := rfl

@[simp] lemma solo_only (x : Depth S {k}) : solo k (only x) = x := by
  ext ⟨i, j⟩
  cases Subsingleton.elim i (one k)
  rfl

lemma only_cone {N : Stand v {k}} {x : Depth S {k}} :
    only x ∈ (N.atSlot (one k)).cone ↔ x ∈ N.cone := by
  refine ⟨fun h j => ?_, fun h => h _⟩
  rw [Subsingleton.elim j (one k)]
  exact h

lemma only_prod (x : Depth S {k}) :
    (∏ i, only x i) = ∏ j, x j := by
  symm
  rw [Fintype.prod_prod_type x, Fintype.prod_unique]
  rfl

lemma stand_only (N : Stand v {k}) :
    (N.atSlot (one k)).stand = N := by
  apply Stand.ext
  funext j
  rw [Subsingleton.elim j (one k)]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
