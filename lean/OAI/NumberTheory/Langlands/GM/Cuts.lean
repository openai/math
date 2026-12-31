module

public import OAI.NumberTheory.Langlands.GM.WordExp

/-!
# Invariant tensors cutting out the group.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM

open Matrix
open scoped Kronecker
variable {ι J J' : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype J'] [DecidableEq J']
local notation "A" => Matrix ι ι ℂ
local notation "B" => Matrix J J ℂ

def Shape.Fixed (s : Shape ι J) (G : Subgroup (Aˣ)) (v : J → ℂ) : Prop :=
  ∀ h ∈ G, s.act h *ᵥ v = v

structure CutsOut (G : Subgroup (Aˣ)) (s : Shape ι J) : Prop where
  mem : ∀ g : Aˣ, (∀ v, s.Fixed G v → s.act g *ᵥ v = v) → g ∈ G

def HasCut (G : Subgroup (Aˣ)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (s : Shape ι J), CutsOut G s
