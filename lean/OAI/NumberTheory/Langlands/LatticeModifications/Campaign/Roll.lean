module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Counter

/-!
# Pose stickers and rectangular stands
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Filter Set Sampling Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
  {I : Type*} {U : UFrame I} {v : I → Venue l y}
  {Q : Shape (l.roster B)} {C : Scene Q l.field}


namespace Landing

def port {D J X : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
    {G : Plaques J D} (L : Landing l B D) (T : Booth G X) (depth : ℝ → Prop) :
    Port G X (Poster l B) :=
  ⟨T,L.Bounded,depth,fun b => L.Honest b.toPacket⟩

end Landing

namespace Watcher

variable (r : Station I l y) (a : Badges) (w : Watcher r.v Q)

/-- Registry witnessing label and string appearances. -/
def roll {D : Type} (hv : w.view.Views a.slots) (C : Scene Q l.field)
    (L : Landing l B D) (s : Sounding) :
    Registry (r.poses a) C.Strings D where
  repr n i x z y :=
    r.Allows a n i x ∧ s.Tested (w.side hv) n x ∧
    z ∈ L.support ∧ L.label z = w.label hv i x ∧ w.back hv C i x = y

variable {D : Type} {Z : Finset ℕ}

def launch (w : Watcher v Q) (x : C.Strings) (i) : (w.scene i).Strings :=
  C.rep (w.scene i) x

def stand (w : Watcher v Q) (hv : w.view.Views Z) (M : Layout l y Z)
    (b : Bill C.Strings D (Poster l B)) :
    Stand v Z :=
  M.stand hv w.sees (w.launch b.x) b.foot


/-- Wharf with registry and stands as above. -/
def wharf {A : Type*} [Lattice A]
    (hv : w.view.Views Z) (ha : a.slots = Z) (C : Scene Q l.field)
    (L : Landing l B D) (s : Sounding) (M : Layout l y Z)
    (v : Viewport U) (P : Surface (U.Sky (r.poses a)) A) :
    Wharf P C.Strings D (Poster l B) :=
  billWharf r a v P (w.roll r a (ha ▸ hv) C L s) (w.stand hv M)

end Watcher
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
