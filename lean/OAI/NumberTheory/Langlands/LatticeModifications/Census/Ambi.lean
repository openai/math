module

public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant

/-!
# Inspecting fees in every orientation

Gives Trap and Regular for each orientation under refocusing by a
suitable voltage. Used to mix anchors; not promising full sales on
the flipped chart.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Campaign Wall

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

structure Census.Ambi (c : Census) : Prop where
  survey {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B}
    {D : Diadem g} {k : Crown D} {y : ℕ → S.QuakeShape} {Z : Finset ℕ}
    (hk : c.accept k) (X : D.Rig) (hx : k.on X)
    (G : g.Guard y Z) (v : Venue l y) (s x P a)
    (fit : D.Fits (G.tags v)) (legal : ∀ i, (v.quake (G.slot i)).Legal)
    (u : B → Bool) (d) :
    ∃ (f : Lens (g.scene u (G.tags v))),
      ∃ h : Sticker (l.setting B).plaques (g.scene u (G.tags v)).Strings, ∃ r,
      (G.viewAt u).Matched v s x P a _ f.w f.V ∧
      f.Steady r ∧ h.Regular (g.scene u (G.tags v)).ball r ∧ f.Trap h ∧
      ∀ z b, h b (Rise.strings u z) =
        (k.lamp X (G.tags v)).post d b (Rise.strings g.base z)

end OAI.NumberTheory.Langlands.LatticeModifications
