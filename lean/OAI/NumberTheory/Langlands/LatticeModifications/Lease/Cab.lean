module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Ride
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Treaty
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Twinkle

/-!
# Paid rooms and rides

The room standing is independent of what has actually been paid.
It requires KH (bare) standing at the joint chamber, and unary axis
licence (`Backed`) at both axes.

The same Zoom is kept through rides. It need not be encoded in
bare standing. Currencies: a Hop with `c` means downstream fees
are `c` times upstream fees; a Stair uses currency ratio one.
Axis-only lamps of course need not in general change by this ratio.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease

open Cuisine Primetime Stereo Tide PIT Supply Emission
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {T : Theme I} {U : UFrame I} {T' : Theme J} {V : UFrame J}
variable {x : Years K T} {y : Years K T'} {t : Twin}
variable {m : T.Records} {n : T'.Records}


variable (z : Zoom t Z)
variable [GeneralizedBooleanAlgebra Z]

structure PairRoom (p : x.Buttons) (s : ℕ → ℕ) (r : Recipe U (x.lamp m) Z)
    (k : Bool → XP.Narrow x) : Prop extends Room z.σ p s r where
  pos (i) : 0 < z.aperture i
  backed (i) : (k i).Backed U (subface t i) (z.aperture i) m p s

structure PairHop {b : U.Branch V} (f : Shift x b y) (c : ℝ) (p : x.Buttons) (q : y.Buttons)
    (s : ℕ → ℕ) (r : Recipe U (x.lamp m) Z) (v : Recipe V (y.lamp n) Z)
    (k : Bool → XP.Narrow x) (e : Bool → XP.Narrow y) : Prop
    extends Hop z.σ f c p q s r v where
  pos : 0 < c
  tw (i) : XP.Twinkles f.calendar (subface t i) (k i) (e i) m n

structure PairStair {n : T.Records} (p : x.Buttons)
    (s : ℕ → ℕ) (r : Recipe U (x.lamp m) Z) (v : Recipe U (x.lamp n) Z)
    (k : Bool → XP.Narrow x) : Prop extends Stair z.σ p s r v where
  aligns (i) : ∀ᶠ j in U.f, (k i j).Aligns (subface t i) (m j) (n j)

/-- Requested renewal lemma schema (no scalar earnings). -/
structure RenewLaw : Prop where
  hop {K : Ac.{0}} [Tensor K] {Z : Type} [GeneralizedBooleanAlgebra Z]
    {t : Twin} {z : Zoom t Z}
    {I J : Type} {T : Theme I} {T' : Theme J} {U V}
    {x : Years K T} {y : Years K T'} {m : T.Records} {n : T'.Records}
    {p q s} {r : Recipe U (x.lamp m) Z} {v : Recipe V (y.lamp n) Z}
    {b : U.Branch V} {f : Shift x b y} {c k e} :
    PairRoom z p s r k → PairRoom z q s v e → PairHop z f c p q s r v k e →
    (Licence z r k ↔ Licence z v e)
  stair {K : Ac.{0}} [Tensor K] {Z : Type} [GeneralizedBooleanAlgebra Z]
    {t : Twin} {z : Zoom t Z}
    {I : Type} {T : Theme I} {U} {x : Years K T} {m n : T.Records}
    {p s} {r : Recipe U (x.lamp m) Z} {v : Recipe U (x.lamp n) Z} {k} :
    PairRoom z p s r k → PairRoom z p s v k → PairStair z p s r v k →
    (Licence z r k ↔ Licence z v k)

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
