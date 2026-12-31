module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Clef
public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Voice

/-!
# Radios

Placement of a wire as the quotient of an ambient wire whose clef
duality is tuned to some aerial with an auxiliary bundle (amplifier).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tone

open CategoryTheory.Langlands
open Filter Mirror
open scoped Ac ENNReal


open Hum

variable {I : Type} {g : I → Gear} {U : UFrame I}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

structure Radio (k : ∀ i, Clef (g i) (C i)) (v : Viewport U)
    (P : Wire g) (X : Aerial C) where
  B : Wire g
  tuner : ∀ i, Tuner (k i) (B i) (X.bundle i)
  q : ∀ i, Mor (B i) (P i)
  split : ∀ᶠ i in U.f, ∃ s, s ≫ₐ q i = aid (P i)
  fits : ∀ᶠ i in U.f, (g i).c.W ≤ v.W i


namespace Radio

variable {k : ∀ i, Clef (g i) (C i)} {v : Viewport U}
  {P : Wire g} {X : Aerial C} (x : Radio k v P X)

/-- Powered-upon target. -/
abbrev target : Aerial C where
  bundle i := (k i).J (x.B i).op
  unit i := X.unit i * len _ (win 1 (x.tuner i).pad)
  unit_pos i := mul_pos (X.unit_pos i) (x.tuner i).pos

abbrev meter : I → ℝ := (x.target.sound v).scale

lemma meter_pos (i) : 0 < x.meter i := (x.target.sound v).scale_pos i

abbrev pull (a : Cut P) : Cut x.B :=
  fun i => ((g i).c.ev.map (x.q i)).pull (a i)

abbrev big (i) (a : (g i).c.Cut (x.B i)) : Sb (x.target.bus v i) :=
  if h : (g i).c.W ≤ v.W i then
    (up _ h).push ((k i).ramp _ a).ofDual
  else ⊥

def note (i) (a : (g i).c.Cut (P i)) : Sb (x.target.bus v i) :=
  x.big i (((g i).c.ev.map (x.q i)).pull a)


/-- Cut heard from an ambient input. -/
def heard [Serre.Available.{0}] (a : Cut x.B) : Sb (x.target.base v) :=
  x.target.sub v fun i => x.big i (a i)

/-- Cut heard from a wire input. -/
def signal [Serre.Available.{0}] (a : Cut P) : Sb (x.target.base v) :=
  x.heard (x.pull a)

lemma signal_eq [Serre.Available.{0}] (a : Cut P) :
    x.signal a = x.target.sub v (fun i => x.note i (a i)) := rfl


/-- Square over an arbitrary split of targets. -/
def Follows {Q R : Wire g} {Y Z : Aerial C} (y : Radio k v Q Y) (z : Radio k v R Z)
    (f : Pair P Q R) (d : Aerial.Sends x.target y.target z.target) : Prop :=
  ∀ᶠ i in U.f, ∃ b,
    (x.q i ⊗ₐ y.q i) ≫ₐ f i = b ≫ₐ z.q i ∧
    (k i).J.map b.op ≫ₐ ((k i).J.mul (x.B i).op (y.B i).op).inv = d.send i

end Radio
end OAI.NumberTheory.Langlands.LatticeModifications.Tone
