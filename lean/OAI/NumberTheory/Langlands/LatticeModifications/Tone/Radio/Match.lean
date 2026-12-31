module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Radio.Power
public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Watt
import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Swim

/-!
# Matched splits over matched tuners
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tone
open Filter Mirror
open scoped Ac ENNReal


namespace Radio

open CategoryTheory.Langlands

open Hum

variable {I : Type} {g : I → Gear} {U : UFrame I}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    {k : ∀ i, Clef (g i) (C i)} {v : Viewport U}
    {P : Wire g} {X : Aerial C} (x : Radio k v P X)

abbrev pad : Booster C where
  bundle i := (x.tuner i).pad
  pos i := (x.tuner i).pos

abbrev watt : Aerial.Watt X where
  target := x.target
  gain := x.pad
  plug i := (x.tuner i).e.symm
  unit _ := rfl

variable {Q R : Wire g} {Y Z : Aerial C} (y : Radio k v Q Y) (z : Radio k v R Z)

def Matches (f : Pair P Q R) (d : Aerial.Sends X Y Z)
    (φ : x.pad.Feeds y.pad z.pad) : Prop :=
  ∀ᶠ i in U.f, ∃ b,
    (x.q i ⊗ₐ y.q i) ≫ₐ f i = b ≫ₐ z.q i ∧
    (x.tuner i).Matches (y.tuner i) (z.tuner i) b (d.send i) (φ.feed i)

variable {x y z}
    {f : Pair P Q R} {d : Aerial.Sends X Y Z} {φ : x.pad.Feeds y.pad z.pad}

set_option backward.isDefEq.respectTransparency.types false in
lemma Matches.follows (h : Matches x y z f d φ) :
    Follows x y z f (d.watt x.watt y.watt z.watt φ) := by
  filter_upwards [h] with i hi
  obtain ⟨b, sq, tune⟩ := hi
  exact ⟨b, sq, tune.trans (by simp [Aerial.Sends.watt, Aerial.Sends.boost, watt]; rfl)⟩

variable [∀ i, Subsingleton (Eval (C i))]

variable {D E : Wire g}

lemma light_pair (hd : Light D) (he : Light E) : Light (pair D E) := by
  intro i
  rw [pair, (g i).g.isRank.tensor, hd i, he i, mul_one]

def powerFeed (hd : Light D) (he : Light E) (φ : x.pad.Feeds y.pad z.pad) :
    (x.power D hd).pad.Feeds (y.power E he).pad (z.power _ (light_pair hd he)).pad where
  feed i := Tuner.powerFeed (hd i) (he i) (light_pair hd he i) (φ.feed i)

lemma Matches.power (h : Matches x y z f d φ) (hd : Light D) (he : Light E) :
    Matches (x.power D hd) (y.power E he) (z.power _ (light_pair hd he))
      (Hum.power f D E) d (powerFeed hd he φ) := by
  filter_upwards [h] with i hi
  obtain ⟨b, sq, tune⟩ := hi
  exact ⟨Palet.swim b (D i) (E i),
    (swim_square _ _ _ _ _ _ _ sq.symm).symm, tune.power (hd i) (he i) (light_pair hd he i)⟩

end Radio
end OAI.NumberTheory.Langlands.LatticeModifications.Tone
