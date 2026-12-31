module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ring
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate

/-!
# Folded ledger geometry for one CM mission

The unfolded clock colors (including auxiliary variants, needed to
buy pulses) are common. After folding, clock colors can depend on mission;
they are stationary through the late angles. The actual venue tags here
**are** allowed to change through angles.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
open Filter Supply

variable {F : Type} [Field F] [NumberField F]

abbrev CMPlan (S : FieldSetup F) := Col → S.clock.Variant → S.Dial

namespace Maple

variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {J I K : Type}
variable (M : S.Maple J) (f : Face) (α : S.CMPlan) (r : l.Rigging J I) (i : I)

def Still : Prop :=
  ∀ c ∈ f, ∀ v, (M.ink 1).Static (α c v)

structure Weather (u : Filter K) (T : K → Terrain l (fun _ => r.nest.shape))
    (θ : K → J → Cyc.K p) : Prop where
  reads : r.Reads M i
  at_col (c) (h : c ∈ f) :
    ∃ s color, (∀ v, (M.ink 1).At (r.stop i s) (α c v) (S.dial color v)) ∧
    ∀ᶠ j in u, (T j).side c = s ∧ (T j).colors c = color ∧
      r.Contact M i s (θ j) ((T j).venue.tag c.1)

end Maple
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
