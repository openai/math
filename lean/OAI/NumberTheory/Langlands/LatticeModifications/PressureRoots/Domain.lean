module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch

/-!
# Manuscript anchors for pressure

MS 100–106,153–171; 171–188. Through fixed
positive depths centered at limiting tags, over a compact arch plaque;
products across slots; offsets constrained as usual. We include the
possibility of an intersection of two such anchors (`Bank.double`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Topology.Langlands

open FieldSetup Plaque MGL Filter Set
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}

local instance actionReanchor : MulAction l.Jᵐᵒᵖ (AutoSpace S.n F) := l.action

/-- Which charts supply centers at a slot? -/
def Bank.Uses (b : Bank) (z : ℕ) (u : Set Bool) : Prop :=
  match b with
  | .facing s => u = {s z}
  | .joint => ∃ s, u = {s}
  | .double => u = univ

/-- A product of compact marked plaques with boxes transported over them.
The center strings are at limiting tags when used for converging venues.
Boxes on a slot with two anchored sides can use different depths.
We don't require the two centers themselves to form a compatible pair
(though that too is cofinal). -/
structure MSAnchor (b : Bank) (v0 : Venue l y) (A : Badges) where
  side : A.slots → Set Bool
  uses (z : A.slots) : b.Uses z (side z)
  foot : A.slots → l.geometry.Foot
  closed (z) : IsClosed ((foot z).mask : Set (Offset S.n F))
  chart (z) : ∃ K, IsCO K ∧ (foot z).Reads K
  center (z : A.slots) (s : side z) : (v0.quake z).String s
  depth (z : A.slots) (s : side z) : ((y z).profile s).BoxIdx → ℝ
  native (z s) : Profile.Native (p : ℝ) (depth z s)

namespace MSAnchor

variable {b : Bank} {v0 : Venue l y} {A : Badges}

variable (a : MSAnchor b v0 A)

/-- Pose in all boxes and on the plaques themselves (not tubes). Transport
in this chart uses the same string coordinates throughout the plaque. -/
def domain (r : Station I l y) : Set (Σ i, r.poses A i) :=
  {x | x.2.Inside r.x (r.micro x.1) A ∧
    (∀ z, (x.2.pair z).label ∈ (a.foot z).trace) ∧
    ∀ z s, Tags.String.LinkBox (a.depth z s) (a.center z s) ((x.2.pair z).string s)}

/-- A smaller class of anchors. -/
def Tight : Prop :=
  (∃ d > (0 : ℝ), ∀ z s j, a.depth z s j = d) ∧
  ∀ z : A.slots, ∃ u : (v0.quake z).Pair, ∀ s, a.center z s = u.string s

end MSAnchor

/-- Finite unions of anchor domains. -/
def regions {b : Bank} {v0 : Venue l y} {A : Badges} (r : Station I l y)
    (s : Finset (MSAnchor b v0 A)) : Set (Σ i, r.poses A i) :=
  ⋃ a ∈ s, a.domain r

/-- The allowed anchors and tiers describe the same domains,
up to reframing and eventuality. -/
structure Reanchors (b : Bank) (r : Station I l y) (A : Badges) (q : Filter I) : Prop where
  fits (s : Finset (MSAnchor b r.v0 A)) : ∃ n, regions r s ⊆ b.tier r A n
  covers (n) : ∃ s : Finset (MSAnchor b r.v0 A), (∀ a ∈ s, a.Tight) ∧
    ∀ᶠ i in q, ∀ x, ⟨i,x⟩ ∈ b.tier r A n →
      ∃ u, Reframe x u ∧ ⟨i,u⟩ ∈ regions r s

lemma Bank.Uses.nonempty {b : Bank} {z} {u} (h : b.Uses z u) : u.Nonempty := by
  cases b with
  | facing => cases h; exact singleton_nonempty _
  | joint => obtain ⟨_,rfl⟩ := h; exact singleton_nonempty _
  | double => cases h; exact univ_nonempty

lemma Bank.sideCount_iff_uses (b : Bank) (z : ℕ) (f : Bool → Prop) :
    b.sideCount z f ↔ ∃ u, b.Uses z u ∧ ∀ s : u, f s := by
  cases b <;> simp [sideCount, Uses]
  rename_i side
  cases side z <;> simp

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
