module
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Season

/-!
# Aura campaigns

Basic licensing for mixed-kernel issuance on actual era trajectories
(M0 layer of the vertical aperture mechanism).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Supply Anchor Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}

/-- Scene temperature needed for charging a coupon; a dial, an actual trajectory,
and a compatible deck (not necessarily of constant shape). -/
structure Dial.Pass (g : Dial l a) (D : Daylight S) (d : Deck U)
    (T : I → Terrain l fun _ => a) (t : Terrain l fun _ => a) : Prop where
  approval : g.Approval D U T t
  covers : d.Covers g.pair.face
  under : ∃ f, d.Under f ∧ Terrain.Season U f T ∧
    ∀ c ∈ d, Terrain.Season.In f T c.tempo.regime.lo

/-- An actual aura campaign (any width invocation happens *on* the campaign).
Doesn't fix a dial. -/
structure Well (l : S.Scope p) (a : S.QuakeShape) (U : UFrame I) (s : Script) where
  d : Deck U
  T : I → Terrain l fun _ => a
  t : Terrain l fun _ => a
  m : (s.theme I).Records

variable {s : Script}

structure Well.Licensed (x : Well l a U s) (D : Daylight S)
    (ask : Terrain l (fun _ => a) → s.Request) (g : Dial l a) : Prop where
  pass : g.Pass D x.d x.T x.t
  ok : Theme.Patch.OK (S := s.theme I) (ask ∘ x.T) x.d x.m

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
