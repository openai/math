module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.TideCross
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Fabric

/-!
# Large supply of tickets

Specification strengthened by singleton packets with precise width.
Used in stepping across years and across enlargements / lenses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge

/-!
## Paired swells of exact year widths
-/

section
open PIT Supply Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I}
variable {p : Lamps M} {S T : Finset ℕ} {x y : Qty}
variable {X Y X' Y' : Batch M.N} {a b : ℝ}

/-- The difference between current widths and target is eventually literally zero. -/
def Sharp (M : Machine I) (s : Station I) (x : Qty) (X : Batch M.N) (a : ℝ) : Prop :=
  ∃ u m, (∀ᶠ i in s.U.f, u i = x) ∧ Swell M s x X u m a

structure Duet (M : Machine I) (s : Station I) (S T : Finset ℕ)
    (x y : Qty) (a b : ℝ) (X Y : Batch M.N) : Prop where
  left : Sharp M (s.onSlots S) x X a
  right : Sharp M (s.onSlots T) y Y b
  both : Sharp M s (x+y) (X.mul Y) (a*b)

lemma Duet.beat (h : Duet M s S T x y a b X Y) :
    Beat M s S T x y a b X Y := by
  obtain ⟨_,_,_,l⟩ := h.left
  obtain ⟨_,_,_,r⟩ := h.right
  obtain ⟨_,_,_,p⟩ := h.both
  exact ⟨⟨_,_,l⟩, ⟨_,_,r⟩, ⟨_,_,_,p⟩⟩

open Emission Tide
variable {K : Ac.{0}} [Tensor K]

/-- Production by single-grain batches. No validity assumption on buoy metadata. -/
def Duets (l : Lot K I) (S T : Finset ℕ) (x y : Qty) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∃ X Y : Buoy I K,
    Duet l.M l.hedge.st S T x y a b (X.batch l) (Y.batch l)

lemma Duets.exists {l : Lot K I} (h : Duets l S T x y) (ha : 0 < a) (hb : 0 < b) :
    ∃ X Y, Beat l.M l.hedge.st S T x y a b X Y := by
  obtain ⟨_,_,e⟩ := h a b ha hb
  exact ⟨_,_,e.beat⟩

end

/-!
## Healthy pair of widths
-/

section
open PIT Supply Cuisine Tide Emission Filter

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {l : Lot K I} {k : Lot K J} {S T : Finset ℕ} {x y : Qty}

structure Jacquard (l : Lot K I) (S T : Finset ℕ) (x y : Qty) : Prop where
  fabric : Fabric l.hedge.st l.v.lamp S T
  cal : ∃ v, Calories l.hedge.st l.v.lamp v
  xwhite : (l.hedge.st.F.onSlots S).White x
  ywhite : (l.hedge.st.F.onSlots T).White y
  duets : Duets l S T x y

namespace Jacquard
variable (h : Jacquard l S T x y) (g : Jacquard k S T x y)

def rateX : ℝ := h.fabric.left.cal.choose x / g.fabric.left.cal.choose x
def rateY : ℝ := h.fabric.right.cal.choose y / g.fabric.right.cal.choose y

lemma rateX_pos : 0 < h.rateX g :=
  div_pos (h.fabric.left.cal.choose_spec.pos h.xwhite)
          (g.fabric.left.cal.choose_spec.pos g.xwhite)

lemma rateY_pos : 0 < h.rateY g :=
  div_pos (h.fabric.right.cal.choose_spec.pos h.ywhite)
          (g.fabric.right.cal.choose_spec.pos g.ywhite)

end Jacquard

end

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
