module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Lyric
public import OAI.NumberTheory.RankCircuits.LT.Outer.GoodOne

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

class Whistle : Prop where
  band {S : Set Primes}
    {ω : (Ade ℚ)ˣ →* ℂ} {t : Primes → ℂ} {W}
    (hs : S ∈ cofinite)
    (occ : Occurs S ω (fun p _ => t p)) (pads : Pads (K := ℚ) S W) :
    Outer.Band t S
  goodOne {S : Set Primes}
    {ω : (Ade ℚ)ˣ →* ℂ} {t : Primes → ℂ} {W}
    (hs : S ∈ cofinite)
    (occ : Occurs S ω (fun p _ => t p)) (pads : Pads (K := ℚ) S W)
    (square : ω ^ 2 = 1)
    (odd : ∀ v : Spot ℚ none, ω (v.place.postU (-1)) = -1)
    (values : ∀ p ∈ S, ∀ v : Spot ℚ (some p), ω v.P = Outer.tri p) :
    Outer.GoodOne t S
