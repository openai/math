module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Complex parameters

We use a common semiring `Param G` of classes of finite-dimensional, continuous, semisimple
complex representations of a topological group `G`. This avoids quotient/isomorphism plumbing
in statements of local and global correspondences and their functoriality.

Implemented as the actual characters of continuous representations. Character equality
identifies precisely the semisimplification. Each parameter also has a chosen semisimple
representative `P.rep`. This file only gives the definitions and character interface.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Semisimple parameter (class represented by its character). -/
structure Param (G : Type*) [Group G] [TopologicalSpace G] where
  /-- Character. -/
  char : G → ℂ
  isChar : ∃ X : FRep ℂ G, X.IsContinuous ∧ X.char = char

variable {G H J : Type*} [Group G] [Group H] [Group J] [TopologicalSpace G]
  [TopologicalSpace H] [TopologicalSpace J]

/-- Semisimplification as parameter. -/
def FRep.toParam (X : FRep ℂ G) (h : X.IsContinuous) : Param G :=
  ⟨X.char, X, h, rfl⟩

@[simp] theorem FRep.char_toParam (X : FRep ℂ G) (h : X.IsContinuous) :
    (X.toParam h).char = X.char := rfl

namespace Param

variable (P Q : Param G)

/-- Characters suffice to identify parameters. -/
@[ext] theorem ext {P Q : Param G} (h : P.char = Q.char) : P = Q := by
  cases P
  cases Q
  congr

theorem char_injective : Function.Injective (char (G := G)) := fun _ _ => ext

-- Choose a semisimple representative where possible; existence in general will be a theorem,
-- keeping the semisimplification dependency out of the basic API.
private theorem exists_rep :
    ∃ X : FRep ℂ G, X.IsContinuous ∧ X.char = P.char ∧
      ((∃ Y : FRep ℂ G, Y.IsContinuous ∧ Y.char = P.char ∧ Y.Semisimple) → X.Semisimple) := by
  by_cases h : ∃ Y : FRep ℂ G, Y.IsContinuous ∧ Y.char = P.char ∧ Y.Semisimple
  · obtain ⟨X, hc, he, hs⟩ := h
    exact ⟨X, hc, he, fun _ => hs⟩
  · obtain ⟨X, hc, he⟩ := P.isChar
    exact ⟨X, hc, he, fun h' => (h h').elim⟩

/-- Chosen semisimple representative. -/
@[no_expose] def rep : FRep ℂ G := Classical.choose (exists_rep P)

theorem isContinuous_rep : P.rep.IsContinuous :=
  (Classical.choose_spec (exists_rep P)).1

@[simp] theorem char_rep : P.rep.char = P.char :=
  (Classical.choose_spec (exists_rep P)).2.1

theorem semisimple_rep_of_exists
    (h : ∃ X : FRep ℂ G, X.IsContinuous ∧ X.char = P.char ∧ X.Semisimple) :
    P.rep.Semisimple :=
  (Classical.choose_spec (exists_rep P)).2.2 h

@[simp] theorem toParam_rep : P.rep.toParam P.isContinuous_rep = P :=
  ext P.char_rep

@[elab_as_elim]
theorem induction_on {motive : Param G → Prop} (P : Param G)
    (toParam : ∀ (X : FRep ℂ G) (h : X.IsContinuous), motive (X.toParam h)) :
    motive P := by
  rw [← P.toParam_rep]
  exact toParam _ _

/-- Dimension. -/
def dim : ℕ := P.rep.dim

/-- Irreducible parameter. -/
def Simple : Prop := P.rep.Simple

/-- Determinant. -/
def det : G →* ℂ := P.rep.det

/-- Eigenvalues of the action of an element (not Euler roots). -/
def roots : G → Multiset ℂ := P.rep.roots

/-- Dimension of Hom of representations. -/
def homDim : ℕ := P.rep.homDim Q.rep

/-- Pull back along a continuous homomorphism (and semisimplify). -/
def comp (f : H →ₜ* G) : Param H where
  char x := P.char (f x)
  isChar := by
    obtain ⟨X, hX, e⟩ := P.isChar
    exact ⟨X.comp f, fun x l => (hX x l).comp f.continuous, by rw [← e]; rfl⟩

@[simp] theorem char_comp (f : H →ₜ* G) (x : H) :
    (P.comp f).char x = P.char (f x) := rfl

@[simp] theorem comp_id :
    P.comp (ContinuousMonoidHom.id G) = P := rfl

theorem comp_comp (f : H →ₜ* G) (g : J →ₜ* H) :
    (P.comp f).comp g = P.comp (f.comp g) := rfl

end Param
end OAI.NumberTheory.Langlands
