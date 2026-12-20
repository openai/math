module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Occurs
public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

class Lyric : Prop where
  attune {K : Type} [Field K] [NumberField K] {S : Set Primes}
    {ω : (Ade K)ˣ →* ℂ} {t : Tones K} {W}
    (good : ∀ p ∈ S, Good K p)
    (occ : Occurs S ω t) (pads : Pads S W) :
    ∀ᶠ n in atTop, Attuned S ω t (W n)
  thin {K : Type} [Field K] [NumberField K] {S : Set Primes}
    {t : Tones K} {W f g}
    (good : ∀ p ∈ S, Good K p) (ac : AllComplex K)
    (pad : Pad S W)
    (hf : Singer S 1 t f) (wf : W.act f = f)
    (hg : Singer S 1 t g) (wg : W.act g = g)
    (ng : g ≠ 0) : ∃ c : ℂ, f = c • g
  fixed {K : Type} [Field K] [NumberField K] {S : Set Primes}
    {t : Tones K} {W f}
    (good : ∀ p ∈ S, Good K p) (ac : AllComplex K)
    (pad : Pad S W)
    (hf : Singer S 1 t f) (wf : W.act f = f)
    (σ : K →+* K)
    (stable : ∀ p ∈ S, ∀ v : Spot K (some p), t p (v.under σ) = t p v)
    (push : W.push (GL2.map (Ade.map σ)) = W) :
    ∀ x, f (GL2.map (Ade.map σ) x) = f x
  conjugate {K : Type} [Field K] [NumberField K] {S : Set Primes}
    {t : Tones K} (occ : Occurs S 1 t) (σ : K →+* K) :
    Occurs S 1 (fun p v => t p (v.under σ))
  twist {K : Type} [Field K] [NumberField K] {S : Set Primes}
    {ω : (Ade K)ˣ →* ℂ} {t : Tones K} (occ : Occurs S ω t)
    (χ : (Ade K)ˣ →* ℂ) (continuous : Continuous χ)
    (d : ℕ) (pos : 0 < d) (power : χ ^ d = 1)
    (principal : ∀ a, χ (Ade.diagU a) = 1)
    (unit : ∀ p ∈ S, ∀ v : Spot K (some p), ∀ z : v.Fˣ, ‖z.val‖ = 1 →
      χ (v.place.postU z) = 1) :
    Occurs S (ω * χ ^ 2) (fun p (v : Spot K (some p)) => χ v.P * t p v)
