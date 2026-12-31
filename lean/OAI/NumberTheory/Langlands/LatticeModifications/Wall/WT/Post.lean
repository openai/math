module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portrait
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Window.Square

/-!
# Posts

One stage of economic geometry used to issue and compare weight measurements.
There is a stock of counters with geometric views over one node.
Reading through a dye gives a quote; an admissible dye can also be
read through a rig by the chart-book geometry.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT

open AG Mint Filter Ordnance Plaques

universe v
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ α β : Type} {X Y : Node R.k}

structure Post (A : Ordnance S) (σ α : Type) (X : Node R.k) where
  cells : Type v
  soon : Filter cells
  q : cells → Counter S σ
  win (i) : Window X (q i)
  U : Subgroup R.JAll
  O : Set R.JAll
  sectors : Finset ℤ
  read (i) : A.D.Dye α → A.Call → VDivR (q i).M.param →ₗ[ℝ] ℝ
  book (i) : A.D.Dye α → A.Booking (q i)

namespace Post

open Topology.Langlands

variable (P : Post A σ α X) (Q : Post B τ β Y)

abbrev Ok (x : A.D.Dye α) := x.Ok P.U P.O

def «quote» (i) (h : (P.q i).Healthy) (x : A.D.Dye α) : A.Quote σ :=
  ⟨_,h,P.read i x⟩


def Hears (i j) (r : A.Call → B.Call → Prop) (t : A.D.Dye α → B.D.Dye β → Prop)
    (m : (P.q i).Map (Q.q j)) :=
  ∀ ⦃x y⦄, P.Ok x → Q.Ok y → t x y →
    ∀ ⦃c : A.Call⦄ ⦃d : B.Call⦄, c.Available → d.Available → r c d →
      ∀ D, Q.read j y d (m.fee D) = P.read i x c D

def Books (i j) (t : A.D.Dye α → B.D.Dye β → Prop)
    (m : (P.q i).Map (Q.q j)) :=
  ∀ ⦃x y⦄, P.Ok x → Q.Ok y → t x y →
    (P.book i x).Pass (Q.book j y) m

variable [Finite σ]

structure Valid (b : A.ChartBook σ) : Prop where
  soon : P.soon.NeBot
  healthy (i) : (P.q i).Healthy
  co : IsCO P.U
  patrol : Patrol P.U P.O
  compact : IsCompact P.O
  pitch : ∀ j ∈ P.O, ∀ i, R.pitch (j i) = 0
  blank (i) {x y} : P.Ok x → P.Ok y → y.mass = x.mass → x.mass ∉ P.sectors →
    P.read i x = P.read i y ∧ P.book i x = P.book i y
  unique (i) {x} : P.Ok x → (P.book i x).Unique
  activate (i) {x} : P.Ok x →
    ∃ (z : A.Rig) (h : b.shelf.Active z)
      (l : (P.quote i (healthy i) x).Leg (b.quote z h) Eq LinearMap.id),
      (Chord.refl A σ).Reserved (P.book i x) (b.booking z) l.map

/-- For all eventual upper cells, some refinement map licenses transfers
for the entire dye relation. -/
def Permits (f : Chord A σ B τ) (t : A.D.Dye α → B.D.Dye β → Prop)
    (p : Y.Roof X) :=
  ∀ i, ∀ᶠ j in Q.soon, ∃ m : (P.q i).Map (Q.q j),
    m.base = f.width ∧ m.Good ∧ m.Lit ∧
    (P.win i).Square (Q.win j) p m ∧
    P.Hears Q i j f.call t m ∧
    (f.pin → P.Books Q i j t m)

end Post
end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
