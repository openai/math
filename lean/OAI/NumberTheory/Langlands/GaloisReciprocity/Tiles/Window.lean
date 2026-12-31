module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stage
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Layout

/-!
# Stages and links

A world is an asymptotic family of valid stages for a fixed mission.
It is independent of the rate clock: some arguments need to make the
rates finer on the *same* world.

Inside a clock, a working band (`Window`) is merely a legitimate
band with affordable width: regularity and energy budget are automatic.
Two working bands with mutual room (`Tunnel`) automatically see a large
gap with all good primes, so the fast propagation estimates apply.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse

variable [Scope] {M : Mission}

/-- Asymptotic world. -/
structure World (L : ∀ [Tick], Stage M) (P : ∀ [Tick], ℝ) : Prop where
  good : {p | ¬ M.good p}.Finite
  valid : Often (L.Valid P)
  works : Often L.toMill.Works
  threshold : Limited (glim L.threshold)

variable [Clock]

/-- A working band. -/
structure Window (b : ∀ [Tick], Band) : Prop where
  good : Often b.Good
  width : Moderate rate (glim b.w⁻¹)

/-- Mutual room between bands. -/
structure Tunnel (s : ∀ [Tick], Side) (b c : ∀ [Tick], Band) : Prop where
  left : Negligible fuel (glim (b.other s / c.m))
  right : Negligible fuel (glim (c.other s.flip / b.m))

/-- Mesh path available. -/
structure Asphalt (L : ∀ [Tick], Stage M) (P : ∀ [Tick], ℝ) : Prop
    extends World L P where
  mesh : Often (L.Mesh P)
  nonneg : 0 ≤ glim P
  budget : Moderate rate (glim P)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
