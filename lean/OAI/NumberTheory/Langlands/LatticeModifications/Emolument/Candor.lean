module

public import OAI.NumberTheory.Langlands.LatticeModifications.Correct

/-!
# The earning calculation around live packets

For the draw of sections through a roll and year earning charges,
the interpolating polynomial at a live packet label, multiplied by
packet rank, computes actual room length.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter

set_option autoImplicit false

open Lab

variable {ι : Type} (U : Studio ι) (Y : Mint U.heart)

abbrev packetCharge (x : U.seed.Obj) (p : U.test.Packet) :=
  Y.metal.price.Z ((U.test.atPacket Y.metal.C p).obj ((U.shadow Y).obj x))

abbrev seedEuler (x : U.seed.Obj) :=
  U.test.euler Y.metal.price ((U.shadow Y).obj x)

/-- Pinned probes: portrait extension, by live packets.
By clean positivity, even out-of-range and after enhancement,
the chosen shadow seed is unique up to iso
(`Portrait.Clean.agree`—also identifies the live isos). -/
structure Candor (n : ℕ) : Prop where
  good : Y.Good 1
  priced : U.test.Priced Y.metal.price n
  positive : (U.test.portrait Y.metal).Positive (U.roll.post Y.up)
  clean : (U.test.portrait Y.metal).Clean
  draws : U.Draws Y (U.shadow Y)
  paid {x p} : U.roll.live x p →
    packetCharge U Y x p = (len U.heart.C (U.roll.obj x p) : ℂ)

variable {U Y} {n : ℕ}

lemma Candor.packet (k : Candor U Y n) (x p) :
    packetCharge U Y x p = U.test.rank p *
      MvPolynomial.eval (rc (qr (U.test.label p))) (seedEuler U Y x) :=
  k.priced.represents _ p

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
