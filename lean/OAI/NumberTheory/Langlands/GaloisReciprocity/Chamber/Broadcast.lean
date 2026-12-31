module
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Music
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchKit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Geo

/-!
# Source for kicks

The compact playback geometry supplies a broadcast (`α`, `β`) tracked
to high accuracy by a finite songbook (`a`, `b`) on pixels.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch Filter Real
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} {U : UFrame I}

structure Songbook (m : Modem E) (g : Geo) where
  a : g.Addr → m.Note
  b : g.Addr → m.Note

structure Broadcast (m : Modem E) (g : Geo) extends Songbook m g where
  α : g.K.Z → m.Note
  β : g.K.Z → m.Note

abbrev Modem.Kit (m : Modem E) (n : ℕ) (S : Set Nat.Primes) :=
  Inverse.PitchKit n (· ∈ S) m.θ.v m.k

def Modem.period (m : Modem E) (n : ℕ) :=
  Inverse.pitchPeriod n m.θ.v m.k

variable {m : Modem E} {g : Geo} {n : ℕ} {S : Set Nat.Primes}

structure Songbook.Sound (b : Songbook m g) (s : Scale) : Prop where
  row (i) : Audible s (b.a i)
  col (i) : Audible s (b.b i)

def SkyStep (K : Sky) (p : Nat.Primes) (z : K.Z) : Prop :=
  ∃ k, z = K.disp p 1 k

structure Broadcast.OK (b : Broadcast m g) (P : m.Kit n S) (s : Scale) : Prop where
  sound : b.toSongbook.Sound s
  row (z : g.K.Z) (h : |z.1.toAdd| ≤ s.M ^ 81) :
    Tunes s (b.α z) (b.a (g.C.tag z))
  col (z : g.K.Z) (h : |z.1.toAdd| ≤ s.M ^ 81) :
    Tunes s (b.β z) (b.b (g.C.tag z))
  play : P.Play m.θ.r.σ b.α b.β (SkyStep g.K)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
