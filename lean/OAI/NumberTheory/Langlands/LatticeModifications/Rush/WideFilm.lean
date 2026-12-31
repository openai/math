module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Venue

/-!
# Film with width variation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush

open Supply Emission
variable {E : Type} [Field E] [NumberField E] {g : FieldSetup E}
variable {P : Nat.Primes} {l : g.Scope P}
variable {L : Ac.{0}} [Tensor L]
variable {S : Script}

/-- Film with varying lamp. -/
structure WideFilm (l : g.Scope P) (L : Ac.{0}) [Tensor L] (S : Script) where
  reel : Variable L S ℝ
  ask {y} : Terrain l y → S.Request

namespace WideFilm

variable (q : WideFilm l L S)

abbrev film : Film l L S := ⟨q.reel.year, q.ask⟩

abbrev dials : q.film.Dials := fun _ => q.reel.buttons

end WideFilm

end OAI.NumberTheory.Langlands.LatticeModifications.Rush
