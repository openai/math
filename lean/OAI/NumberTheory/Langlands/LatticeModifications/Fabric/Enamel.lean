module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.SolutionPad
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Palette.Onyx
public import OAI.NumberTheory.Langlands.LatticeModifications.Furnace

/-!
# The signed Slice selector
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

open Transverse

variable {m m' : Mill K Badge} {B A : Badges} {c : Cell Badge}
variable (r : Book K Badges) (ρ : K → ℝ)

variable (m) in
def colors (c : Cell Badge) : Palette (((m.pad r).cell c).col) :=
  ⟨_, _, ruler ρ _ _, m.padCol r c⟩

variable {r} (T) (g : Chart (m.pad r) H)

def dark (c : Cell Badge) : Slice (H (((m.pad r).cell c).col)) :=
  (colors m r ρ c).onyx H T (solution T (g.col c) (g.test c))

def solid (A : Badges) (G : Finset Badges) (h : G = ∅) :
    Slice (H (((m.pad r).cell ⟨A, G⟩).col)) :=
  h.symm ▸ plain g A

def gem (c : Cell Badge) : Slice (H (((m.pad r).cell c).col)) :=
  if h : c.G = ∅ then solid g _ _ h else dark T ρ g c

def enamel : Chart (m.pad r) H :=
  ⟨g.base, gem T ρ g⟩

theorem enamel_empty (A : Badges) :
    (enamel T ρ g).signed ⟨A, ∅⟩ = plain (enamel T ρ g) A := by
  change gem T ρ g _ = _
  unfold gem
  rw [dite_eq_left rfl]
  rfl

/-- Self-consistency of the signed slice prescription. -/
structure Inlaid : Prop where
  empty (A : Badges) : g.signed ⟨A, ∅⟩ = plain g A
  dark {c : Cell Badge} : c.G ≠ ∅ → g.signed c = dark T ρ g c

theorem inlaid : Inlaid T ρ (enamel T ρ g) where
  empty := enamel_empty T ρ g
  dark h := dite_eq_right h

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
