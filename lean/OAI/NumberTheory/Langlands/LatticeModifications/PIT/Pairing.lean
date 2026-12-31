module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Weed
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slots

/-!
# Slot pair of panels

The raw panel on two disjoint slot groups given by tensoring single-group panels.
The main goal (`PairTarget` below) is that green panels have green pair, under the
book splitting and availability/boundedness hypotheses of `Paired`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Ac

variable {I : Type} {M : Machine I} {p : Lamps M}

namespace Slots

/-- Merge two words. -/
abbrev merge (M : Machine I) (i) (L R A : Tokens) := (M.book i).mul L R A

/-- Merge is isomorphism for slot-split words. -/
def Opens (M : Machine I) (s : Station I) (S T : Finset ℕ) (i : I) : Prop :=
  ∀ A : Tokens, A ⊆ (s.K i).tokens → A.Fits s.F →
    (merge M i (A.onSlots S) (A.onSlots T) A).IsIso

end Slots

open Slots

def Holder.SalRect {B : Bench} {q : Lamp B} (r : Holder q) : Prop :=
  ∀ {X Y : B.N} {A : r.c.Cut X} {D : r.c.Cut Y}, r.sal A → r.sal D → r.sal (r.g.rect A D)

namespace Holders

variable (h : Holders p)

/-- Paired-slot hypotheses. -/
structure Paired (s : Station I) (S T : Finset ℕ) : Prop where
  valid : h.Valid s.U
  deep : h.Deep s.U
  sal : ∀ᶠ i in s.U.f, (h i).SalRect
  knobs : s.Slotted
  split : Bisects s S T
  opens : ∀ᶠ i in s.U.f, Opens M s S T i
  left : (s.onSlots S).wild.MarkBounded M
  right : (s.onSlots T).wild.MarkBounded M

/-- The rectangular tensor panel. -/
def pair (S T : Finset ℕ) (P Q : h.Panel) : h.Panel :=
  fun i (A : Tokens) =>
    (h i).c.map (merge M i (A.onSlots S) (A.onSlots T) A)
      ((h i).g.rect (P.cut i (A.onSlots S)) (Q.cut i (A.onSlots T)))

def PairTarget : Prop :=
  ∀ {s S T}, h.Paired s S T → ∀ {P Q}, h.Green (s.onSlots S) P →
    h.Green (s.onSlots T) Q → h.Green s (h.pair S T P Q)

end Holders

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
