module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Lamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Guard.Fresco
public import OAI.NumberTheory.Langlands.LatticeModifications.Census
public import OAI.NumberTheory.Langlands.LatticeModifications.Matched
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Warrant

/-!
# Radiant Era interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Campaign Wall

namespace Crown
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B}
  {D : Diadem g} (k : Crown D) (X : D.Rig)

def lamp (z : g.Tags) : Statute X.farm (g.scene g.base z) :=
  X.M.lamp X.r D.stamp.t _ (k.crop X)

variable {y : ℕ → S.QuakeShape} {Z : Finset ℕ} {I : Type*}

abbrev ward (hx : k.on X) (G : g.Guard y Z) (r : Station I l y) (U : UFrame I)
    (a : Badges) (P : Reserve) (hv : G.view.Views a.slots) :=
  (k.lamp X (G.tags r.v0)).ward r U a (G.watcher r.v) hv
    (k.price X hx (g.split (G.fresco r.s0 r.x P a)))

end Crown

namespace Census

structure Shines (c : Census) : Prop where
  proper {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B}
    {D : Diadem g} {k : Crown D} (hk : c.accept k) {z} (fit : D.Fits z)
    (X : D.Rig) : (k.lamp X z).Proper
  long {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B}
    {D : Diadem g} {k : Crown D} (hk : c.accept k) {z} (fit : D.Fits z)
    (X : D.Rig) : (k.lamp X z).Long

structure Radiant (c : Census) : Prop extends c.Shines where
  lens {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B}
    {D : Diadem g} {k : Crown D} {y : ℕ → S.QuakeShape} {Z : Finset ℕ}
    (hk : c.accept k) (X : D.Rig) (hx : k.on X)
    (G : g.Guard y Z) (v : Venue l y) (s x P a)
    (fit : D.Fits (G.tags v)) (legal : ∀ i, (v.quake (G.slot i)).Legal) :
    ∃ f, (k.lamp X (G.tags v)).pass (k.price X hx (g.split (G.fresco s x P a))) f ∧
      G.view.Matched v s x P a _ f.w f.V

end Census
end OAI.NumberTheory.Langlands.LatticeModifications
