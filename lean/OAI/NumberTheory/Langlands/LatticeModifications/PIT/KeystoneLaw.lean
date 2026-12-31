module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Keystone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Control
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterDraft

/-!
# Unary keystone law

Keystone deliveries at the canonical office-reading port;
flat (level) switching for rank and for clearance is available.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-- Annual draft operation at raw bids. -/
class BidLaw : Prop where
  maker {I D : Type} {M : Machine I} {s : Term I D}
      (c : Challenge M s) :
    ∃ a : c.Maker, a.Good

/-- Clearance using internal displacement trials, at a given Crew. -/
structure Kept {I D ι : Type} {M : Machine I} [AddCommGroup D]
    (e : Edict M D ι) (a : Crew M D) : Prop where
  ready : a.Ready e
  flat : a.Sound e True

class KeystoneLaw : Prop where
  kept {I D ι : Type} {M : Machine I} [AddCommGroup D] [Serre.Available.{0}]
      {e : Edict M D ι} {o : Office M D} :
    Keystone e o → Kept e (fun r => r = o.reader e.st.U)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
