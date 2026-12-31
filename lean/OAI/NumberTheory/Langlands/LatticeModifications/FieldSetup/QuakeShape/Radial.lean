module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Strike
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil

/-!
# The pure pose of a mosaic

No tags or local frames beyond the one tag β and polygon bases.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  (a : S.QuakeShape)

/-- Creation data. -/
abbrev star (l : S.Scope p) : l.Quake := ⟨a,fun _ => Coil.beta p⟩

def mint (s : Bool) (l : S.Scope p) (m : Mosaic (a.arr s).word)
    (v : m.Levels) (g : m.Bases (AinfC p)) : (a.star l).String s :=
  (m.strike (P := a.profile s) v ((a.star l).tags s) (Coil.beta p).z (fun _ => rfl) g).string

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape
