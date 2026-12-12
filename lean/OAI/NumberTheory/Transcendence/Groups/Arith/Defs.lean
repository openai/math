module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.GroupTheory.Commensurable
public import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Arithmetic and neat subgroups

We work inside a concrete linear algebraic group on complex points, with the
ℚ-structure given by that embedding when applicable.

`Arithmetic` is for the subgroup in the whole group (before restriction to a
connected domain).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ))

/-- Points with coordinates in R. -/
def subpoints (R : Type*) [CommRing R] [Algebra R ℂ] : Subgroup G :=
  (GeneralLinearGroup.map (algebraMap R ℂ) : GL n R →* GL n ℂ).range.subgroupOf G

variable {G}

/-- A rational arithmetic subgroup. -/
structure Arithmetic (Γ : Subgroup G) : Prop where
  rational : Γ ≤ subpoints G ℚ
  commensurable : Γ.Commensurable (subpoints G ℤ)

/-- Eigenvalues generate no nontrivial roots of unity. -/
def NeatElement (g : GL n ℂ) : Prop :=
  ∀ a ∈ Subgroup.closure {a : ℂˣ | a.val ∈ spectrum ℂ g.val}, IsOfFinOrder a → a = 1

/-- A neat subgroup. -/
def Neat (Γ : Subgroup G) : Prop := ∀ g ∈ Γ, NeatElement g.val

theorem Neat.mono {Γ Δ : Subgroup G} (h : Neat Δ) (hle : Γ ≤ Δ) : Neat Γ :=
  fun _ h' => h _ (hle h')

theorem mem_subpoints {R : Type} [Field R] [Algebra R ℂ] {x : G} :
    x ∈ subpoints G R ↔ IsRationalPoint R x.val :=
  isRationalPoint_gl_iff_range.symm

end OAI.NumberTheory.Transcendence.Groups
