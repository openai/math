module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Genesis
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Mic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Geo
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Spools
public import OAI.ArithmeticGeometry.Langlands.ZpMatRep
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.MotionArtin

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Supply interface for pitch/farm/chamber geometry

An `Stem` includes one tower, its tape, and static entropy
environment with passive mounting. The Bakery supplies a Stem
certified to support the whole surface apparatus (at any valid
backdrop), spools for readings, and
uniform marker/heating estimates.
-/

open ArithmeticIntersections FundamentalCurve

structure Stem where
  B : Base
  E : Base
  T : Tower B
  A : T.Atlas
  S : Static
  C : Climate S
  b : MountOp S B.R

namespace Stem

open ArithmeticGeometry.Langlands

structure Valid (u : Stem) : Prop where
  base : u.B.Valid
  emitter : u.E.Valid
  spools (c : Backdrop u.T) : ∃ a : Spools (c.seat u.A) u.b u.E, a.Valid
  tower : u.T.Valid
  countable : SecondCountableTopology u.T.K
  atlas : u.A.Valid
  unit : u.A.Unit
  mount : u.b.Valid
  climate : u.C.Valid

/-- A full surface package at one backdrop. -/
structure Shoot (u : Stem) (c : Backdrop u.T) where
  F : Surface c.sky u.S
  D : Deck (c.seat u.A) u.b F
  P : (c.seat u.A).Peeler
  sound : F.Sound
  sampling : F.Sampling
  excess : F.Excess
  pad : F.Pad
  deck : D.Good
  peeler : P.Valid
  clings : D.Clings P
  exposed : (D .low).Exposed
  fair : (D .high).Fair
  mantle [u.B.R.Coherent] : (D .low).Mantle

abbrev Shoot.geo {u : Stem} {c} (s : Shoot u c) (p : Pitch.Pixel c.sky) : Pitch.Geo :=
  ⟨_, _, s.F, p⟩

variable [PeriodRings]

/-- Uniform winding estimates. The representation and mask-field
are fixed, but not backdrop, label quotient, scales or sheet. -/
structure Ripe (u : Stem) : Prop where
  rim {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
      (ρ : ZpMatRep ℓ (AbsGal ℚ) ι) (hg : ρ.barRep.Geometric) (he : ρ.barRep.Effective)
      (G : GField) :
    ∃ b > 0, ∀ (c : Backdrop u.T) [c.Valid] (s : Shoot u c)
      {H : GField} (π : c.sky.G →ₜ* H.G),
      (∀ x, π (c.q.proj x) = GalCompact.artin u.T.K H x) →
      Rim.Law s.F u.C.mic ρ G π b

structure Grows (u : Stem) : Prop extends Valid u, Ripe u where
  shoot (c : Backdrop u.T) [c.Valid] : Nonempty (Shoot u c)

theorem Valid.grows [GenesisAPI] {u : Stem} (hu : u.Valid) (hr : u.Ripe) : u.Grows := by
  let := hu.base
  let := hu.tower
  let := hu.countable
  let := hu.atlas
  let := hu.unit
  refine ⟨hu, hr, fun c _ => ?_⟩
  obtain ⟨F, D, P, h, i, j, k, l, m, n, p, q, r⟩ := c.genesis u.A u.b hu.mount
  exact ⟨⟨F, D, P, h, i, j, k, l, m, n, p, q, r⟩⟩

end Stem

def Bakery [PeriodRings] : Prop :=
  ∃ u : Stem, u.Grows

end OAI.NumberTheory.Langlands.GaloisReciprocity
