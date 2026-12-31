module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Blend
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Squeeze

/-!
# Unary plate viewed on mixed words

`Sale`: a unary *price* comparison asserted on ordinary words.
Hypothesis on the mixed side alone: tightness by squeezing. Hypothesis
on the unary side: slotwise generation by transferable probes (`Free`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

variable {p : Lamps M} (s : PIT.Station I) (w : Qty) (slots : Finset ℕ)

/-- Active/passive slot separation. -/
structure Allocated (A B : Tokens) : Prop where
  active : ∀ t ∈ A, t.slot ∈ slots
  passive : ∀ t ∈ B, t.slot ∉ slots

/-- Joint word, active and spectator parts. -/
def crowd (A B : I → Tokens) := fun i => A i ∪ B i

/-- High-marker words to test at this aperture. -/
structure Intent (A B : I → Tokens) (m : I → Supply.Marker) : Prop where
  mark : Mark s w (crowd A B) m
  spare : RoleSpare s.U (crowd A B)
  high : ∀ᶠ i in s.U.f, (m i).low = false
  alloc : ∀ᶠ i in s.U.f, Allocated slots (A i) (B i)

/-- `Ble` in both directions. -/
def Beq (p : Lamps M) (m : I → Supply.Marker) {W : ∀ i, (p i).C}
    (a b : ∀ i, Sb (W i)) := Ble s p m a b ∧ Ble s p m b a

/-- Extend a cut to mixed slots. -/
def market (p : Lamps M) (i) (A B : Tokens) (L : (p i).Cut (M.V i A)) :
    (p i).Cut (M.V i (A ∪ B)) :=
  ((p i).eval.map ((M.book i).mul A B (A ∪ B))).push ((p i).wr L (M.V i B))

/-- Ordinary comparison. -/
def Plain (P Q : Plate p) :=
  ∀ A B m, Intent s w slots A B m →
    (∀ᶠ i in s.U.f, (crowd A B i).Plain) →
    (∀ᶠ i in s.U.f, (p i).Free (Q.cut i (A i))) ∧
      Beq s p m (fun i => P.cut i (crowd A B i))
        (fun i => market p i (A i) (B i) (Q.cut i (A i)))

/-- Squeezed mixed plate agreeing on ordinary words with a unary-slot assay. -/
structure Sale (P Q : Plate p) : Prop where
  squeeze : Squeeze s w w P P
  plain : Plain s w slots P Q

variable {slots}

theorem Allocated.disjoint {A B} (h : Allocated slots A B) :
    Disjoint A B :=
  Finset.disjoint_left.mpr fun _ ha hb => h.passive _ hb (h.active _ ha)

theorem Allocated.mono {A B A' B'} (h : Allocated slots A B) (ha : A' ⊆ A) (hb : B' ⊆ B) :
    Allocated slots A' B' :=
  ⟨fun t hx => h.active t (ha hx), fun t hx => h.passive t (hb hx)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
