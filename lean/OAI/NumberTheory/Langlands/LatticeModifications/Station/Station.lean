module

public import OAI.NumberTheory.Langlands.LatticeModifications.MicroLens
public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule
public import OAI.NumberTheory.Langlands.LatticeModifications.Venue

/-!
# A station of string scanners

Here we only keep the color, score, geometry and speed parameters.
Use these over a campus (physical arithmetic) and at the donor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

/-- Data over a microscopic regime with fixed field, donor and shapes. -/
@[ext]
structure Station (I : Type*) (l : S.Scope p) (y : ℕ → S.QuakeShape) where
  x : Badge → Chip
  lens : I → MicroLens
  s : I → Schedule S.clock
  s0 : Schedule S.clock
  v : I → Venue l y
  v0 : Venue l y

namespace Station

variable {I J : Type*} {l : S.Scope p} {y : ℕ → S.QuakeShape} (r : Station I l y)

def reindex (f : J → I) : Station J l y where
  x := r.x
  lens := r.lens ∘ f
  s := r.s ∘ f
  s0 := r.s0
  v := r.v ∘ f
  v0 := r.v0

abbrev micro (i : I) : Badge → Micro := (r.lens i).micro

abbrev mass (A : Badges) (i : I) : ℝ := A.mass (r.micro i)

abbrev unit (q : Gears) (A : Badges) (i : I) : ℝ := A.unit q (r.s i) r.x (r.micro i)

lemma mass_pos (A : Badges) (i : I) : 0 < r.mass A i := Badges.mass_pos ..

lemma unit_pos (q : Gears) (A : Badges) (i : I) : 0 < r.unit q A i := Badges.unit_pos ..

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
