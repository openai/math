module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wet
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Sprint

/-!
# Entering the Era renewal sweep

OnAir ⇒ SprintTerms for the posted driver chambers. We allow any post whose
certified slots are eligible Era slots.

For wet turns, we assume the turn predicate includes every movement required.
Usually exactly XP.Live (so the predicate with nonnegative fee and closed cap
face). For dry we only need the zero-fee turns at sunrays.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open PIT Supply Keel Filter Cuisine Cube Sleeve
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I} {v : Viewer M}

def torches (u : Promoter v) : Office M ℚ :=
  ⟨v, along u.s.F u.aperture u.torches⟩

def wetTrack (u : Promoter v) : Route M :=
  wet u.s (torches u) u.aperture

def SlotPost (s : Station I) (post : Post M) :=
  ∀ {A m x E c}, post A m x E c → Slot (M := M) s A m x E c

namespace Program
variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
  {P : Program s v Z}

def spots (S : P.Spots) (a : Bool) : Spot P.recipe :=
  ⟨fun z A _ x E _ b => S a z x b (.word A E)⟩

namespace Airs
variable {S : P.Spots} {post : Post M}
  (h : P.Airs S) (sends : SlotPost s post)

include h sends

theorem offer (a : Bool) :
    (P.wage a).Offer post (spots S a) (P.xi a) where
  covers lease atSlot z := h.covers lease (sends atSlot) z
  price lease atSlot z := h.exact_price lease (sends atSlot) z

private theorem sprint (a b : Bool) (d : ℕ) (height : (P.side b).d ≤ d)
    (w : Qty) (r : ℚ) (along : a ≠ b → r = 0) (turn : (P.side b).turn w r) :
    ∃ l, Broadcast (P.side b) w r l ∧
      (P.wage a).Sprint post (spots S a) (P.side b).s w r d l := by
  obtain ⟨l, ok, drive⟩ := h.drivers turn
  refine ⟨l, ok, ok.stock, ?_⟩
  intro Y Q f A m x E c u pay grid spins
  have box : Packed s f A m x E c :=
    ⟨fun t => sends (grid.slot t), grid.paves, grid.diamond⟩
  have test := drive (Nat.lt_succ_of_le height) a x u along spins.pose
    (fun v t e => ⟨spins.width v t e, spins.fee v t e⟩) pay box
  exact ⟨test.edges, test.clears⟩

theorem wetTerms (a : Bool) (d : ℕ) (height : (P.side a).d ≤ d)
    (lit : (P.side a).lights)
    (turn : ∀ w r, XP.Live (P.side a).s.F (P.side a).aperture w r →
      (P.side a).turn w r) :
    (P.wage a).SprintTerms post (spots S a) (P.side a).s (wetTrack (P.side a)) d := by
  intro w r pitch
  obtain ⟨l, ok, sprint⟩ := h.sprint sends a a d height w r (fun e => (e rfl).elim)
    (turn w r pitch)
  refine ⟨l, sprint, fun φ valid pay => ?_⟩
  exact wet_admits (ok.active lit (Nat.lt_succ_of_le height) pay) valid

theorem dryTerms (a b : Bool) (d : ℕ) (height : (P.side b).d ≤ d)
    (turn : ∀ w, (P.side b).s.F.Sunray w → (P.side b).turn w 0) :
    (P.wage a).SprintTerms post (spots S a) (P.side b).s (dry (P.side b).s v) d := by
  rintro w _ ⟨pitch,rfl⟩
  obtain ⟨l, ok, sprint⟩ := h.sprint sends a b d height w 0 (fun _ => rfl)
    (turn w pitch)
  refine ⟨l, sprint, fun φ valid pay => ⟨valid, ?_⟩⟩
  exact Flight.Runs.endorsed (ok.bare rfl (Nat.lt_succ_of_le height) pay) valid

theorem cross
    (matchAll : ∀ a, (P.wage a).Matches post (spots S a))
    (a : Bool) (z : Z) (x : Qty) (u t : ℚ) (lease : P.lease a x u)
    (lease' : P.lease (!a) x t) (car : P.cross a x u t z)
    {A m E c} (sl : post A m x E c) :
    (P.wage a).share z x u (.word A E) ≤ (P.wage (!a)).share z x t (.word A E) := by
  rw [← matchAll a lease sl z, ← matchAll (!a) lease' sl z]
  exact h.carrier lease lease' (sends sl) z car

end Airs
end Program

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
