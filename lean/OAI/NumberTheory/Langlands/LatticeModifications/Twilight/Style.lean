module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Cradle
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Maple

/-!
# The short palette and its block geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}


/-- Geometry preceding the choice of donor. -/
structure Style (S : FieldSetup F) where
  a : S.QuakeShape
  J : S.Leg → Bool

namespace Style

variable (s : Style S)

abbrev nest (l : S.Scope p) : l.Nest :=
  ⟨s.a,s.J,0⟩

abbrev rig (l : S.Scope p) (I : Type) : l.Rigging Unit I :=
  ⟨s.nest l,1,0⟩

def maple : S.Maple Unit where
  step := s.a.step
  packet i := if s.J i then some () else none

structure Ready (l : S.Scope p) : Prop where
  ordinary : s.a.Ordinary
  active : ∃ i, s.J i
  arranged : ∃ m, ∀ z, ((s.nest l).cue z).Arranged false s.J m

variable {s}

lemma Ready.nest (h : s.Ready l) : (s.nest l).Ready := by
  obtain ⟨m,r⟩ := h.arranged
  exact (⟨s.a,false,s.J,m,r⟩ : l.Rig).fits

lemma Ready.neutral (h : s.Ready l) : Neutral l.perm (s.a.profile false).word := by
  obtain ⟨m,r⟩ := h.arranged
  exact (⟨s.a,false,s.J,m,r⟩ : l.Rig).neutral

abbrev Ready.cradle (h : s.Ready l) : Anchor.Cradle l s.a :=
  .of _ h.nest

variable (s)


/-- Kept constant even on Far. -/
def Clear (p : Nat.Primes) (f : Face) (x : Col → S.clock.Color) : Prop :=
  ∀ c ∈ f, S.clock.Strict (s.a.order false) (x c) ∧ S.clock.Spread (Real.log p) (x c)

/-- Convenient extra shutter range. -/
structure Short (p : Nat.Primes) (f : Face) (x : Col → S.clock.Color) : Prop where
  clear : s.Clear p f x
  band : ∀ c ∈ f, ∀ i, x c i ∈ Set.Icc shutter (shutter + Digit.logP p)
  aux (c) (h : c ∈ f) (i : S.clock.Aux) (v j) :
    S.clock.variantColor (x c) v ⟨.inr i,j⟩ ∈ Set.Icc shutter (shutter + Digit.logP p)

def colors (z : StringTag p) : S.Timbre p
  | .inl i => if s.J i then z else Coil.beta p
  | .inr _ => Coil.beta p

def fog (p : Nat.Primes) : S.Timbre p :=
  s.colors (Tag.residual p _)

def wind (p : Nat.Primes) (k : ℤ) : S.Timbre p :=
  if k = 0 then fun _ => Coil.beta p
  else s.colors (Tag.F k (Coil.beta p))

variable (l) (x : Col → S.clock.Color)

abbrev near : Terrain l (fun _ => s.a) :=
  ⟨x, fun _ => false, ⟨fun _ _ => Coil.beta p⟩⟩

abbrev lag (k : ℤ) : Terrain l (fun _ => s.a) :=
  ⟨x, fun _ => false, ⟨fun _ => s.wind p k⟩⟩

abbrev mist : Terrain l (fun _ => s.a) :=
  ⟨x, fun _ => false, ⟨fun _ => s.fog p⟩⟩

lemma lag_zero : s.lag l x 0 = s.near l x := rfl

end Style

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
