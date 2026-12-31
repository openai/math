module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightFine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Chord
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Dye

/-!
# Offers

Finite priced representatives for a measurement. The counter and
eligible script stay fixed; we equip it with call readings as a
function of the sector and plaque. In comparisons we may pass to an
arbitrarily fine common plaque level, and then use saturation to probe
the original representatives.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance
open AG Lab Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]

/-- Quoted instruction. -/
structure Leaf (A : Ordnance S) (σ : Type) [Finite σ] where
  val : A.Quote σ
  script : val.q.desk.Script
  eligible : val.q.dir.Eligible script
  book : A.Booking val.q

namespace Leaf

/-- At least one rig reads the instruction. -/
def Reached (l : Leaf A σ) (b : A.ChartBook σ) :=
  ∃ (x : A.Rig) (h : b.shelf.Active x), Nonempty (l.val.Leg (b.quote x h) Eq LinearMap.id)

/-- A refinement leg respecting bookings. -/
abbrev Booked {b : A.ChartBook σ} (l : A.Leaf σ) {x h}
    (i : l.val.Leg (b.quote x h) Eq LinearMap.id) :=
  (Chord.refl A σ).Reserved l.book (b.booking x) i.map

/-- Common refinement giving a symbolic measurement identity. -/
def Mix (b : A.ChartBook σ) (l l' : Leaf A σ) (c : ℂ) (l'' : Leaf A σ) :=
  ∃ (x : A.Rig) (h : b.shelf.Active x)
    (i : l.val.Leg (b.quote x h) Eq LinearMap.id)
    (i' : l'.val.Leg (b.quote x h) Eq LinearMap.id)
    (i'' : l''.val.Leg (b.quote x h) Eq LinearMap.id),
    l.Booked i ∧ l'.Booked i' ∧ l''.Booked i'' ∧
    (b.q x).desk.Blend (i.hom.script l.script)
      (i'.hom.script l'.script) c (i''.hom.script l''.script)


def Same (b : A.ChartBook σ) (l l' : Leaf A σ) :=
  ∃ (x : A.Rig) (h : b.shelf.Active x)
    (i : l.val.Leg (b.quote x h) Eq LinearMap.id)
    (i' : l'.val.Leg (b.quote x h) Eq LinearMap.id),
    l.Booked i ∧ l'.Booked i' ∧
    (b.q x).desk.Agree (i.hom.script l.script) (i'.hom.script l'.script)

end Leaf

/-- Offer. A fixed counter and script, with readings that can depend
on sector and plaque. Only used on coins, under `Offer.Valid`. -/
structure Offer (A : Ordnance S) (σ : Type) [Finite σ] where
  q : Counter S σ
  healthy : q.Healthy
  script : q.desk.Script
  eligible : q.dir.Eligible script
  U : Subgroup R.JAll
  O : Set R.JAll
  read : ℤ → Set A.D.D → A.Call → VDivR q.M.param →ₗ[ℝ] ℝ
  sectors : Finset ℤ
  book : ℤ → Set A.D.D → A.Booking q

namespace Offer

open Topology.Langlands

variable (w : A.Offer σ)

def leaf (δ : ℤ) (c : Set A.D.D) : Leaf A σ :=
  ⟨⟨w.q,w.healthy,w.read δ c⟩,w.script,w.eligible,w.book δ c⟩

/-- For every interior aperture, there is a rate tag of the right degree
and a positive radial window. -/
def Issued (j : ℕ) :=
  ∀ y, (orthant σ).Pos y → ∃ (t : RateTag) (r : ℝ), t.j = j ∧
    w.q.dir.Cheap w.script t r (w.q.dir.old.vec y)

def test (δ) (c) := w.leaf δ (flood w.U c)

structure Valid (b : A.ChartBook σ) : Prop where
  co : IsCO w.U
  patrol : Patrol w.U w.O
  coloring : A.D.plaques.Colorable w.U (w.O \ w.U)
  reach (δ) {c} : A.D.plaques.Coin w.U w.O c → (w.leaf δ c).Reached b
  unique (δ) {c} : A.D.plaques.Coin w.U w.O c → (w.leaf δ c).book.Unique
  blank {δ} (out : δ ∉ w.sectors) {c} : A.D.plaques.Coin w.U w.O c →
    w.leaf δ c = w.leaf δ ∅
  union (δ) {c c'} : Disjoint c c' →
    A.D.plaques.Coin w.U w.O c → A.D.plaques.Coin w.U w.O c' →
    A.D.plaques.Coin w.U w.O (c ∪ c') →
    Leaf.Mix b (w.leaf δ (c ∪ c')) (w.leaf δ c) 1 (w.leaf δ c')

/-- Ready for upward saturation. -/
def CanTest (V : Subgroup R.JAll) (c : Set A.D.D) :=
  V ≤ w.U ∧ A.D.plaques.Coin V w.O c

end Offer

end Ordnance

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
