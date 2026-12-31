module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.DustCost
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Cost.Meter

/-!
# Oracle for positive signed-word estimates

This interface describes the exact inputs to the vacuum argument
from a frozen badge inventory with a speed order. The word "oracle"
only suggests using these lemmas as black boxes: they are separately
to be proved in all applications.

Conventions:

* Strictly positive normalization per badge. Word normalization uses
  only the fastest in each slot (energy ribbons already built in).
* Rank, insertion, completion cube and dust nullities measured at
  the ordinary resolution, here called a trace.
* One fixed active face `F`. Multi-slot trim and bank only needed on F.
  Unary tests allow all words in any active slot (even over larger palettes).
* Fee sizes arbitrary here: we only need ray dust of one grain size.
* Errors additive in normalized rank units. A uniform modulus
  for insertion tests, the only quantitative requirement here.
  No quantitative dependence on traces, inventories or speeds is
  allowed in this modulus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Dust

/-- Strictly positive price per badge. -/
structure RateCard where
  rate : Badge → ℝ
  pos : ∀ b, 0 < rate b

def RateCard.slot (r : RateCard) (A : Badges) (s : ℕ) : ℝ :=
  if h : (A.onSlots {s}).Nonempty then (A.onSlots {s}).sup' h r.rate else 1

def RateCard.unit (r : RateCard) (A : Badges) : ℝ :=
  ∏ s ∈ A.slots, r.slot A s

def RateCard.scale (r : RateCard) : Scale where
  factor t := r.rate t.markBadge
  pos _ := r.pos _

def RateCard.copies (r : RateCard) (A Y : Badges) (n : ℕ) : ℕ :=
  ⌊r.unit A / (n * r.unit Y)⌋₊

def width (A : Badges) (c : Col) : ℝ := A.width c

def UpTo (R : ℝ) (A : Badges) : Prop := ∀ c, width A c ≤ R

def Fat (δ : ℝ) (A : Badges) : Prop :=
  ∀ s ∈ A.slots, ∃ k, δ ≤ width A (s,k)

def Balanced (A : Badges) := ∃ w : ℝ, 0 < w ∧ UpTo w A ∧ Fat (w/2) A

def ray (L : Face) (a : ℝ) (c : Col) : ℝ := if c ∈ L then a else 0

/-- Signature for a fixed inventory and speed order within slots. -/
structure Shelf where
  inventory : Badges
  active : Face
  slower : Badge → Badge → Prop

namespace Shelf
variable (S : Shelf)

def Lags (Y X : Badges) : Prop :=
  ∀ y ∈ Y, ∃ x ∈ X, y.slot = x.slot ∧ S.slower y x

def First (s : ℕ) (A : Badges) (x : Badge) : Prop :=
  x ∈ A ∧ x.slot = s ∧ ∀ y ∈ A, y.slot = s → y ≠ x → S.slower y x

structure Unary (s : ℕ) (A : Badges) : Prop where
  sub : A ⊆ S.inventory
  active : s ∈ S.active.slots
  slots : A.slots = {s}

structure Multi (A : Badges) : Prop where
  sub : A ⊆ S.inventory
  nonempty : S.active.Nonempty
  face : A.face ⊆ S.active
  slots : A.slots = S.active.slots

structure Square (s : ℕ) (A : Badges) {n : ℕ} (j : Fin n → Badges) : Prop where
  ctx : S.Unary s A
  each : ∀ i, S.Unary s (j i)
  lags : ∀ i, S.Lags (j i) A
  disj : ∀ i, Disjoint A (j i)
  pairs : Pairwise (Function.onFun Disjoint j)
  covers : ∀ i, A.face ⊆ (j i).face
  same : ∀ i k, (j i).width = (j k).width

structure Fee (s : ℕ) (L : Face) (d : Cell Badge) (a h : ℝ) : Prop where
  base : S.Unary s d.A
  slots : L.slots = {s}
  width_base : width d.A = ray L a
  grains : d.G.Nonempty
  each : ∀ Y ∈ d.G, S.Unary s Y
  width_grains : ∀ Y ∈ d.G, width Y = ray L h
  lags : ∀ Y ∈ d.G, S.Lags Y d.A
  disj : ∀ Y ∈ d.G, Disjoint d.A Y
  pairs : (d.G : Set Badges).Pairwise Disjoint
  grain_pos : 0 < h
  surplus : d.G.card * h < a

structure Appends (L : Face) (d : Cell Badge) (X : Badges) : Prop where
  disj : Disjoint X d.A
  grains : ∀ Y ∈ d.G, Disjoint X Y
  lags : S.Lags d.A X
  face : X.face ⊆ L

/-- Bank test: all products into the same total word; the
left input is slow, containing a private-fastest badge per slot. -/
structure Bank (A : Badges) {n : ℕ} (Y Z : Fin n → Badges) : Prop where
  total : S.Multi A
  left : ∀ i, S.Multi (Y i)
  right : ∀ i, S.Multi (Z i)
  cat : ∀ i, CatWords (Y i) (Z i) A
  lags : ∀ i, S.Lags (Y i) (Z i)
  privateMax : ∀ s ∈ S.active.slots, ∀ i,
    ∃ x, S.First s (Y i) x ∧ ∀ j, i ≠ j → x ∉ Y j
  same : ∀ i j, (Y i).width = (Y j).width

end Shelf

open Filter
open scoped Topology

/-- Uniform estimates. Given width bound, target loss and positive
width margin, get (i) allowed grain width, (ii) trim tolerance, (iii)
minimum number of bank branches. Also sets size of completion cubes. -/
structure Tune where
  size : ℕ
  size_pos : 0 < size
  grain : ℝ → ℝ → ℝ → ℝ
  tol : ℝ → ℝ → ℝ → ℝ
  count : ℝ → ℝ → ℝ → ℕ
  pos : ∀ R ε δ, 0 < R → 0 < ε → 0 < δ →
    0 < grain R ε δ ∧ 0 < tol R ε δ ∧ 0 < count R ε δ

variable {I : Type}

def AtMost (U : UFrame I) (f : I → ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, f i ≤ x + ε

variable {N : I → Ac.{0}} [∀ i, Tensor (N i)]

section
variable (U : UFrame I) (S : Shelf) (T : Tune)
  (r : I → RateCard) (c : ∀ i, Cost (N i))

/-- Trace hypotheses purely on the mill. Includes price speed separation.
The emit and cube tests use the first multiplier. -/
structure Exact (m : ∀ i, Mill (N i) Badge)
    (vol : ℕ → (Col → ℝ) → ℝ) : Prop where
  speed {x y : Badge} :
    x ∈ S.inventory → y ∈ S.inventory → x.slot = y.slot → S.slower x y →
      Tendsto (fun i => (r i).rate x / (r i).rate y) U.f (𝓝 0)
  rank {s A} : S.Unary s A →
    Tendsto (fun i => (c i).rank ((m i).b.v A) / (r i).unit A) U.f
      (𝓝 (vol s (width A)))
  emit {s A j} : S.Unary s A → S.Unary s j → S.Lags j A → Disjoint A j →
    AtMost U (fun i => (c i).loss ((m i).emit A (A ∪ j) {j} j false) /
      (r i).unit A) 0
  cube {s A} {j : Fin T.size → Badges} : S.Square s A j →
    AtMost U (fun i => ((m i).square A (Finset.univ.image j) j).null (c i) /
      (r i).unit A) (vol s (width A))
  fee {s L d a h} : S.Fee s L d a h →
    AtMost U (fun i => ((m i).cell d).null (c i) / (r i).unit d.A)
      (vol s (ray L (a - d.G.card * h)))

/-- Gate test; the only one requiring the signed model on the trace. -/
def Gate (w : ∀ i, Weave (N i) Badge) : Prop :=
  ∀ R ε δ, 0 < R → 0 < ε → 0 < δ →
    ∀ s L d a h X, S.Fee s L d a h → S.Unary s X → S.Appends L d X →
      a ≤ R → UpTo R X → δ ≤ a - d.G.card * h → h ≤ T.grain R ε δ →
      ∀ᶠ i in U.f, ∀ v : Spigot ((w i).v d), v.Rotor (c i).rank →
        (c i).loss ((w i).gate X d v) ≤ ε * (r i).unit X

/-- Joint tests on the active face. -/
structure Joint (b : ∀ i, Book (N i) Badge) : Prop where
  trim {R ε δ} : 0 < R → 0 < ε → 0 < δ →
    ∀ X Y, S.Multi X → S.Multi Y → Disjoint X Y → S.Lags Y X →
      UpTo R (X ∪ Y) → Fat δ Y →
      ∀ᶠ i in U.f,
        Insert.Single (c i) ((b i).mul X Y (X ∪ Y))
          (some (T.tol R ε δ * (r i).unit Y)) (ε * (r i).unit X)
  bank {R ε δ} : 0 < R → 0 < ε → 0 < δ →
    ∀ n, T.count R ε δ ≤ n →
      ∀ A (Y Z : Fin n → Badges), S.Bank A Y Z → UpTo R A →
        ∀ᶠ i in U.f, ∀ t,
          ((t = none ∧ ∀ j, Balanced (Z j)) ∨
            (t = some (T.tol R ε δ * (r i).unit A) ∧ ∀ j, Fat δ (Z j))) →
          Insert.Row (c i) (fun j => (b i).mul (Y j) (Z j) A)
            (fun j => (r i).copies A (Y j) n) t (ε * (r i).unit A)

/-- All trace tests together. -/
structure Oracle (w : ∀ i, Weave (N i) Badge)
    (vol : ℕ → (Col → ℝ) → ℝ) : Prop where
  core : Exact U S T r c (fun i => (w i).toMill) vol
  gate : Gate U S T r c w
  joint : Joint U S T r c (fun i => (w i).b)

end

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
