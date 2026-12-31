module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Auction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two-temperature auction

Variant of the chamber ledger. Discounted offers delivered by coupons
in the reserve. Allows a differently paid residual region, via a floor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point
open Insertion

structure Roast (X I : Type*) where
  E : Set X
  top : X → ℝ
  tip : I → X → Tip ℝ

namespace Roast
variable {X I A B : Type*} (r : Roast X I)

def region (i : I) : Set X :=
  {x ∈ r.E | ¬ (r.tip i x).Flat}

def hall := ⋃ i, r.region i

def sale (s : ℝ) : Auction X I := ⟨r.region,r.top,s⟩

lemma halls : r.hall ⊆ r.E :=
  Set.iUnion_subset fun _ _ h => h.1

lemma attends (i : I) : r.region i ⊆ r.hall :=
  Set.subset_iUnion ..

variable [TopologicalSpace X]
    [Lattice A] [Ranked A] [Lowers A]
    [Lattice B] [Ranked B] [Lowers B]

structure Good (H : ℝ) : Prop where
  soft : Soft r.hall r.top
  bounds (x) : x ∈ r.hall → r.top x ≤ H
  open' (i) : IsOpen (r.region i)
  excl {i j x} : x ∈ r.region i → x ∈ r.region j → i = j

def share (i : I) (x : X) : ℝ := r.top x - (r.tip i x).apex

def Earns (P : Surface X A) (Q : Surface X B) (i : I) (δ κ H : ℝ) :=
  ∃ low high, Pricing P Q r.hall H low high ∧
    (∀ x ∈ r.hall, r.share i x ≤ low x) ∧
    (∀ x ∈ r.region i, high x ≤ r.share i x + δ^2 * κ)

structure Stake (Q : Surface X B) (i : I) (δ κ H fee : ℝ) : Prop where
  valid (x) : x ∈ r.E → (r.tip i x).Good κ
  credit : ∃ a b,
    Bid Q a r.E (fun x => (r.tip i x).lower δ) H ∧
    Bid Q b r.E (fun x => (r.tip i x).upper δ) H ∧ fee ≤ gap b a
  nn : 0 ≤ κ

variable [OrderBot A] {P : Surface X A} {Q : Surface X B} {δ κ H fee : ℝ} {r}

lemma Good.law (g : r.Good H) (hr : P.Rich r.hall) (s) :
    (r.sale s).Law P :=
  Auction.law hr g.open' g.soft

lemma Good.gain (g : r.Good H) (hr : P.Rich r.hall) (hδ : 0 ≤ δ)
    {i} (pc : r.Earns P Q i δ κ H)
    (st : r.Stake Q i δ κ H fee) :
    fee ≤ (r.sale (raise δ κ)).gain P i := by
  obtain ⟨_,_,p,lo,hi⟩ := pc
  obtain ⟨a,b,old,new,w⟩ := st.credit
  refine w.trans ((g.law hr _).tip_le i hδ st.nn le_rfl r.halls st.valid ?_ g.bounds p old new lo hi)
  intro x hx nh
  refine ⟨⟨hx,nh⟩,fun ho => ?_⟩
  obtain ⟨_,ne,y⟩ := Set.mem_iUnion₂.mp ho
  exact ne (g.excl y ⟨hx,nh⟩)

lemma Good.uncharged (g : r.Good H) (hr : P.Rich r.hall) (hδ : 0 ≤ δ)
    {i} (st : r.Stake P i δ κ H fee)
    (untaxed : ∀ x ∈ r.hall, r.share i x = 0) :
    fee ≤ clip (P.env (r.region i) r.top) ⊥ (raise δ κ) := by
  have pc : r.Earns P P i δ κ H :=
    ⟨_,_,Pricing.identity .., fun x hx => (untaxed x hx).le,
      fun x hx => by
        rw [untaxed x (r.attends _ hx)]
        exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) st.nn)⟩
  apply (g.gain hr hδ pc st).trans
  have law := g.law hr (raise δ κ)
  rw [law.gain_eq,clip_eq_gap,sup_bot_eq]
  apply gap_anti_right
  exact (lower_mono _ ((law.forms_region i).extend law.forms_hall (r.attends _))).trans le_sup_left

lemma Good.floor (g : r.Good H) (hr : P.Rich r.hall)
    (i) {c s : ℝ} (c0 : 0 ≤ c) (s0 : 0 ≤ s)
    (cool : ∀ j ≠ i, ∀ x ∈ r.region j, r.top x ≤ c) :
    clip (lower c (P.env (r.region i) r.top)) ⊥ s ≤ (r.sale s).gain P i := by
  let w := r.sale s
  let m := P.env (w.region i) w.top
  let n := P.env (w.others i) w.top
  have law := g.law hr s
  have l : lower c n = ⊥ := by
    refine le_bot_iff.mp (((law.forms_others i) c c0 _).mpr (P.covers_free ?_))
    intro x hx
    obtain ⟨j,nj,y⟩ := Set.mem_iUnion₂.mp hx
    exact sub_nonpos.mpr (cool _ nj _ y)
  have e := ((law.forms_region i).union (law.forms_others i)).env
  rw [Auction.union_others] at e
  have le : lower c (P.env w.hall w.top) = lower c m := by
    change P.env w.hall w.top = m ⊔ n at e
    rw [e, lower_sup, l, sup_bot_eq]
  rw [law.gain_eq,clip_eq_gap,sup_bot_eq]
  apply le_trans _ (gap_lower_le c m _)
  change _ ≤ gap (lower c m) (lower c (lower s (P.env w.hall w.top) ⊔ n))
  rw [lower_sup,l,sup_bot_eq,← lower_add c0 s0,add_comm,lower_add s0 c0,le]
  exact le_rfl
