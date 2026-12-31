module

public import Mathlib.Data.PNat.Basic
public import OAI.NumberTheory.Langlands.AbelBipro
public import OAI.NumberTheory.Langlands.Spigot
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotor

/-!
# Channel codes

Packing an (r+1)-tuple of multiplier choices into the two multipliers
of a binary axis. False through to every channel; true from each channel
to channel zero. Thus the working equations on coordinates take the form

    b₀ M₀ = sum bᵢ Mᵢ          (i = 1, ..., r)

along with dummy equations b₀ M'ᵢ = 0 for i = 2, ..., r.
This only differs from the sum-with-plus-signs convention by sign.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open scoped Ac

variable {N : Ac.{0}} [Tensor N]

/-- Channels on E, each with core C. -/
structure Channels (r : ℕ+) (C E : N) where
  inl : Fin r → Mor C E
  proj : Fin r → Mor E C
  inl_proj (i j) : inl i ≫ₐ proj j = if i = j then aid C else 0
  total : ∑ i, proj i ≫ₐ inl i = aid E

namespace Channels

variable {r : ℕ+} {C E Y : N} (c : Channels r C E)

def e (i : Fin r) : Mor E E := c.proj i ≫ₐ c.inl i

/-- Two arrows packed with given channels.
On each side of the equations, the composite means first do the morphism
on the left, then the one on the right. -/
structure Code (u v : Mor E (Y ⊗ₒ E)) (x : Option (Fin r) → Mor C (Y ⊗ₒ C)) : Prop where
  base (i) : c.inl i ≫ₐ u = x none ≫ₐ Y ◁ₐ c.inl i
  row (i) : c.inl i ≫ₐ v = x (some i) ≫ₐ Y ◁ₐ c.inl 0

end Channels

/-- A tuple source and its common ribbon. -/
structure Packet (r : ℕ+) (Y : N) where
  source : N
  read : Option (Fin r) → Mor source Y
  spout : Spigot source
  ribbon : N

namespace Packet

variable {r : ℕ+} {Y : N} (p : Packet r Y)

/-- Independent innovation criterion. -/
structure Fresh : Prop where
  hot : p.spout.Hot
  split : ∃ s : Option (Fin r) → Mor Y p.source,
    ∀ i j, s i ≫ₐ p.read j = if i = j then aid Y else 0

def Small (ρ : N → ℝ) : Prop := ρ p.spout.carrier = 1

abbrev core : N := p.spout.carrier ⊗ₒ p.ribbon

/-- One of the r+1 rows; multiplier already carrying the ribbon. -/
def line (i : Option (Fin r)) : Mor p.core (Y ⊗ₒ p.core) :=
  RotorSet.pad (p.spout.val ≫ₐ p.read i ▷ₐ _) _

/-- The packed row has the indicated components. -/
def Shows (z : Spigot (bip Y Y)) (c : Channels r p.core z.carrier) : Prop :=
  c.Code (z.val ≫ₐ bip.fst ▷ₐ _) (z.val ≫ₐ bip.snd ▷ₐ _) p.line

end Packet

/-- Packed duo criterion: to test an r+1 literal row via binary charges.
The use of existential channels and ribbon allows freely varying
parenthesizations of the carrier and quotient presentations of the
wire without change of test.
We separately assume rank-one full carrier, so each channel then has
rank 1/r.
-/
def Ready (r : ℕ+) (ρ : N → ℝ) {Y : N} (z : Spigot (bip Y Y)) : Prop :=
  ∃ (p : Packet r Y), p.Fresh ∧ p.Small ρ ∧ ∃ c, p.Shows z c

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
