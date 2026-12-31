module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Auction
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Grid
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A ledger for a charge auction

Shared insertion argument of Paper 4 with shifted metrics. For each
chamber pick the `d` reserved chunks (including all tied chunks; the
constant number allows a common background). The tip apex includes
these chunks; we must pay for the others.

Require tip properties including continuity/energy in a common reservation,
and prices on the bidding sites. Derive a lower bound on the clip of
any covering lattice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

/-- A chamber. -/
def Knot (J C : Type*) [Fintype J] [LinearOrder J] [LinearOrder C] (d : ℕ) :=
  {A : J → Finset C // Chamber d A}

variable {X J C A B : Type*} [Fintype J] [LinearOrder J] [LinearOrder C] {d : ℕ}

namespace Knot

instance [Fintype C] : Fintype (Knot J C d) :=
  by unfold Knot; classical exact inferInstance

def colors (k : Knot J C d) : J → Finset C := k.1

lemma chamber (k : Knot J C d) : Chamber d k.colors := k.2

lemma ext {k l : Knot J C d} (e : k.colors = l.colors) : k = l :=
  Subtype.ext e

lemma keep_exists (k : Knot J C d) :
    ∃ s : Finset J, tied k.colors ⊆ s ∧ s.card = min d (Fintype.card J) := by
  obtain ⟨s, h₁, _, h₂⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (tied k.colors))
    (le_min ((card_tied_le k.colors).trans_eq k.chamber.ties_eq) (Finset.card_le_univ _))
    (by simp)
  exact ⟨s,h₁,h₂⟩

/-- The reserved chunks. -/
def keep (k : Knot J C d) : Finset J := k.keep_exists.choose

lemma tied_keep (k : Knot J C d) : tied k.colors ⊆ k.keep := k.keep_exists.choose_spec.1

lemma card_keep (k : Knot J C d) (n : d ≤ Fintype.card J) : k.keep.card = d :=
  k.keep_exists.choose_spec.2.trans (min_eq_left n)

lemma card_keep_le (k : Knot J C d) : k.keep.card ≤ d :=
  k.keep_exists.choose_spec.2.le.trans (min_le_left ..)

/-- The paid chunks. -/
def paid (k : Knot J C d) : Finset J := k.keepᶜ

/-- The selected colors for payment (only used on paid chunks). -/
def vote (k : Knot J C d) (j : J) : C :=
  (k.chamber.nonempty j).choose

lemma vote_wins [Fintype C] [Nonempty C] {k : Knot J C d} {G : Grid J C}
    {τ : ℝ} (t : 0 ≤ τ) (e : k.colors = G.close τ) {j : J} (hj : j ∈ k.paid) :
    G.cost j (k.vote j) = G.bid j := by
  apply Grid.active_of_unique t <;> rw [← e]
  · exact (k.chamber.nonempty j).choose_spec
  · by_contra! hc
    exact (Finset.mem_compl.mp hj) (k.tied_keep ((mem_tied _).mpr hc))

end Knot

/-- A ledger with reservation tips for each chamber.
Grid, pedestal and markup are needed only on bidding sites. -/
structure Ledger (X J C : Type*) [Fintype J] [LinearOrder J] [LinearOrder C] (d : ℕ) where
  E : Set X
  grid : X → Grid J C
  pedestal : X → ℝ
  markup : X → ℝ
  tip : Knot J C d → X → Tip ℝ
  /-- Margin. -/
  τ : ℝ
  /-- Safety depth. -/
  κ : ℝ

namespace Ledger

variable [Fintype C] [Nonempty C]

/-- Bidding sites for this chamber. -/
def region (l : Ledger X J C d) (k : Knot J C d) : Set X :=
  {x ∈ l.E | ¬ (l.tip k x).Flat}

/-- Bidding sites. -/
def hall (l : Ledger X J C d) : Set X :=
  ⋃ k, l.region k

/-- The top offer, on bidding sites. -/
def top (l : Ledger X J C d) (x : X) : ℝ :=
  l.pedestal x + l.markup x + ∑ j, (l.grid x).bid j

def auction (l : Ledger X J C d) (δ : ℝ) : Auction X (Knot J C d) :=
  ⟨l.region, l.top, raise δ l.κ⟩

/-- The share needing payment by this chamber's meter (at any bidding site). -/
def share (l : Ledger X J C d) (k : Knot J C d) (x : X) : ℝ :=
  l.markup x + ∑ j ∈ k.paid, (l.grid x).bid j

structure Good (l : Ledger X J C d) : Prop where
  pos : 0 < l.κ
  dim : 0 < d
  small : 2 * l.κ * (d + 1) ≤ l.τ
  tip : ∀ k, ∀ x ∈ l.E, (l.tip k x).Good l.κ
  regular : ∀ x ∈ l.hall, (l.grid x).Regular d l.τ
  detect : ∀ k, ∀ x ∈ l.region k, (l.grid x).penalty k.colors ≤ 2 * l.κ
  apex : ∀ k, ∀ x ∈ l.hall, (l.tip k x).apex = l.pedestal x + ∑ j ∈ k.keep, (l.grid x).bid j

omit [Nonempty C] [Fintype C] in
lemma region_hall (l : Ledger X J C d) (k : Knot J C d) : l.region k ⊆ l.hall :=
  Set.subset_iUnion ..

omit [Nonempty C] [Fintype C] in
lemma hall_subset (l : Ledger X J C d) : l.hall ⊆ l.E :=
  Set.iUnion_subset fun _ _ hx => hx.1

variable {l : Ledger X J C d}

lemma Good.colors_eq (g : l.Good) {k : Knot J C d} {x} (h : x ∈ l.region k) :
    k.colors = (l.grid x).close l.τ :=
  (g.regular _ (l.region_hall _ h)).detect g.dim k.chamber
    ((mul_le_mul_of_nonneg_right (g.detect _ _ h) (by positivity)).trans g.small)

lemma Good.share (g : l.Good) (k : Knot J C d) {x} (h : x ∈ l.hall) :
    l.top x - (l.tip k x).apex = l.share k x := by
  rw [g.apex _ _ h]
  unfold top Ledger.share Knot.paid
  linarith only [Finset.sum_add_sum_compl k.keep (l.grid x).bid]

variable [TopologicalSpace X]
    [Lattice A] [Ranked A] [Lowers A]
    [Lattice B] [Ranked B] [Lowers B]
    {P : Surface X A} {Q : Surface X B}

/-- Meters through ceiling `H`. -/
def Priced (l : Ledger X J C d) (P : Surface X A) (Q : Surface X B) (H δ : ℝ) : Prop :=
  ∀ k, ∃ low high, Pricing P Q l.hall H low high ∧
    (∀ x ∈ l.hall, l.share k x ≤ low x) ∧
    (∀ x ∈ l.region k, high x ≤ l.share k x + δ^2 * l.κ)

/-- Reservation pays charges totaling at least `v`, less a margin.
Typical proof: `Tip.gain`, via saturation or exhaustion between
wells (or between constants). -/
structure Backed (l : Ledger X J C d) (Q : Surface X B) (H δ v : ℝ) : Prop extends l.Good where
  isOpen : ∀ k, IsOpen (l.region k)
  soft : Soft l.hall l.top
  ceiling : ∀ x ∈ l.hall, l.top x ≤ H
  charged : ∃ w : Knot J C d → ℝ, v ≤ ∑ k, w k ∧ ∀ k, ∃ a b,
    Bid Q a l.E (fun x => (l.tip k x).lower δ) H ∧
    Bid Q b l.E (fun x => (l.tip k x).upper δ) H ∧
    δ * l.κ * (1 - δ - δ^2)^d * w k ≤ gap b a

variable [OrderBot A] {H δ v : ℝ}

lemma Backed.clip_lower (g : l.Backed Q H δ v) (p : l.Priced P Q H δ)
    (δ0 : 0 ≤ δ) (m : 0 ≤ 1 - δ - δ^2) (r : P.Rich l.hall)
    {a : A} (h : P.Covers a l.hall l.top) :
    δ * l.κ * (1 - δ - δ^2)^d * v ≤ clip a ⊥ (raise δ l.κ) := by
  obtain ⟨w,hw,back⟩ := g.charged
  refine le_trans (mul_le_mul_of_nonneg_left hw
    (mul_nonneg (mul_nonneg δ0 g.pos.le) (pow_nonneg m d))) ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (clip_mono_left ((r.forms g.soft).le h) _ _)
  have v : (l.auction δ).Law P := Auction.law r g.isOpen g.soft
  apply v.le_clip
  intro k
  obtain ⟨b,c,hb,hc,hgap⟩ := back k
  obtain ⟨_,_,price,lo,hi⟩ := p k
  refine hgap.trans (v.tip_le k δ0 g.pos.le le_rfl l.hall_subset (g.tip k) ?_ g.ceiling
    price hb hc (fun _ hx => (g.share k hx).le.trans (lo _ hx)) ?_)
  · intro x hx hn
    have hr : x ∈ l.region k := ⟨hx,hn⟩
    refine ⟨hr, fun hy => ?_⟩
    obtain ⟨i, hne, hi⟩ := Set.mem_iUnion₂.mp hy
    exact hne (Knot.ext ((g.colors_eq hi).trans (g.colors_eq hr).symm))
  · intro _ hx
    exact (hi _ hx).trans (add_le_add (g.share k (l.region_hall _ hx)).ge le_rfl)

end Ledger
end OAI.NumberTheory.Langlands.LatticeModifications.Insertion
