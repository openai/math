module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crochet.Motet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Piano
public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant

/-!
## Era services for unary joints

Combining the unary motet service, accounting wells+tunes and
warden warrants. A proof boundary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall Crochet FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

abbrev Wall.Setting.crownMass {R : Roster} (D : Setting R) : Set D.D → ℝ :=
  D.plaques.μ

namespace Census

structure Fanfare (c : Census) (l : S.Scope p) : Prop where
  piano {I : Type} [Fintype I] [DecidableEq I] (g : Rise l I) :
    ∃ a : Aperture (g.shape g.base), ∀ {D : Diadem g} {k : Crown D},
      c.accept k → ∃ p : D.A.Birch, p.Piano k.epoch D.A.D.crownMass a

  motet {g : Rise l Unit} {D : Diadem g} {k : Crown D} (acc : c.accept k)
      {X} (hX : k.on X) {D' b ℓ} (deal : Deal l D' b ℓ) (ss : Finset Bool) :
    ∃ (Y : D.Rig) (_ : X ≤ Y) (hY : k.on Y),
      ∃ u : Album Y.farm (Marks.single (g.y ()) ss) b, Motet k hY D' u

structure Parade (c : Census) (l : S.Scope p) : Prop
    extends c.Fanfare l, c.Basic, c.Radiant

end Census
end OAI.NumberTheory.Langlands.LatticeModifications
