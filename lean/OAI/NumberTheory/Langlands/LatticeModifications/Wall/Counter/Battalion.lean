module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Tiny
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Refine
public import OAI.NumberTheory.Langlands.AG.GD.Floor

/-!
# Family of counters with tiny refinements
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
open AG Lab _root_.CategoryTheory Space Farm

variable {R : Roster} {S : Shape R} {σ : Type}

universe u

structure Battalion (S : Shape R) (σ : Type) where
  I : Type u
  q : I → Counter S σ
  moves (i j : I) : Set ((q i).Refine (q j))

namespace Battalion

variable (B : Battalion S σ)

structure Regular : Prop where
  sees (i) : (B.q i).M.Sees
  nice {i j f} : f ∈ B.moves i j → f.Nice
  id (i) : Refine.id _ ∈ B.moves i i
  comp {i j k g f} : g ∈ B.moves j k → f ∈ B.moves i j → g.comp f ∈ B.moves i k

def Tiny : Prop :=
  ∀ i J, (B.q i).M.Level J →
    ∃ j, ∃ f ∈ B.moves i j, ∃ d, f.Claims J d ∧ f.Virtue d

/-- Two moves from one source admit a common further move -/
def Ore : Prop :=
  ∀ ⦃i j k f g⦄, f ∈ B.moves i j → g ∈ B.moves i k →
    ∃ l, ∃ s ∈ B.moves j l, ∃ t ∈ B.moves k l, s.comp f = t.comp g

def Meets : Prop :=
  ∀ i ⦃d e⦄, VDivR.Eff d → VDivR.Eff e →
    ∃ j, ∃ f ∈ B.moves i j, f.Splits d e

/-- Enough refinements for calculations with support. -/
class Rich : Prop extends B.Regular where
  healthy (i) : (B.q i).Healthy
  floor (i) : (B.q i).M.special.gd.Floor
  tiny : B.Tiny
  meets : B.Meets

end Battalion
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
