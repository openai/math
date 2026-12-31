module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Tests
public import OAI.NumberTheory.Langlands.RankedBasic

/-!
Incidence conditions in a lattice.

`Incidence Z` is on the background part (Z), with stations, substations and
crossings. `Flights L` are the plus/minus graphs in the whole apparatus (L).
We require only lattice conditions and ranks at this stage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle

structure Incidence (Z : Type) where
  /-- Minus platform. -/
  R : Z
  /-- Plus stations. -/
  P : Bool → Z
  /-- Minus stations. -/
  J : Bool → Z
  /-- Crossings (irrelevant off edges). -/
  T : Bool → Bool → Z

def Incidence.lim {I : Type} {Z : I → Type} {M : Type}
    (q : (∀ i, Z i) → M) (b : ∀ i, Incidence (Z i)) : Incidence M where
  R := q (fun i => (b i).R)
  P j := q (fun i => (b i).P j)
  J k := q (fun i => (b i).J k)
  T j k := q (fun i => (b i).T j k)

structure Flights (L : Type) where
  /-- Plus flights. -/
  G : Bool → L
  /-- Minus flights. -/
  H : Bool → L

variable {Z L : Type} [CompleteLattice Z] [CompleteLattice L] [Ranked L]

/-- Geometry required at each stage (prior to grading).
`i` embeds Z in L, `X` is the cut complementary to Z. No transverse
or strictness conditions are required; they are imposed *after* grading. -/
structure Launch (i : Z → L) (X : L) (b : Incidence Z) (f : Flights L) : Prop where
  leG (j) : f.G j ≤ X ⊔ i (b.P j)
  rkG (j) : rk (f.G j) = rk (i (b.P j))
  leH (k) : f.H k ≤ X ⊔ i b.R
  rkH (k) : rk (f.H k) = rk X + rk (i (b.J k))
  infH (k) : f.H k ⊓ i ⊤ = i (b.J k)
  inter {j k} : Edge j k → f.G j ⊓ f.H k = ⊥
  crossing {j k} : Edge j k → i ⊤ ⊓ (f.G j ⊔ f.H k) = i (b.T j k)

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
