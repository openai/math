module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loom

/-!
# Supplies of motions along a rail

A rail offers a grid of chips, each axis of length `span k`; it licenses
motions sliced by intervals of the same rational duration along all axes,
independently of the starting points. Used for pencils.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube
open scoped Ac

/-- Rack of chips (one year). Each chip has tokens; instruction
carrying any subset thereof. No constraints here. -/
structure Rack {I : Type} (M : Machine I) (i : I) (J : Type) where
  ped : M.N i
  word : J → Tokens
  grab : M.Mask i → (w : Finset J) →
    Car (M.R i) (M.bench i).A (deg (w.biUnion word)) ped ped

variable {I : Type} {M : Machine I} {i : I} {J : Type}

namespace Rack

variable (a : Rack M i J)

def bag (w : Finset J) : Tokens := w.biUnion a.word

def all [Fintype J] := a.bag Finset.univ

def pos (w : Finset J) : Atom (M.N i) Grade := ⟨deg (a.bag w), a.ped⟩

/-- Reinterpret grabbed chips as motion by d. -/
def take (j : M.Mask i) (w : Finset J) (d : Grade) :
    Car (M.R i) (M.bench i).A d a.ped a.ped := by
  classical
  exact if h : deg (a.bag w) = d then (a.grab j w).regrade h else 0

variable [DecidableEq J]

def walk (j : M.Mask i) (w v : Finset J) :
    Ent (M.R i) (M.bench i).A (a.pos w) (a.pos v) := a.take j (v \ w) _

structure Sound : Prop where
  rank : (M.bench i).rank a.ped = 1
  disj : Pairwise (fun j k => Disjoint (a.word j) (a.word k))
  id (j w) : a.walk j w w = Ent.id _ _ _
  seq (j) {u v w} : u ⊆ v → v ⊆ w →
    (a.walk j u v).seq (a.walk j v w) = a.walk j u w

def hop {n : ℕ} (P : Vtx n → Finset J) : Hop M i n :=
  ⟨a.ped, fun s => (a.pos (P s)).g, fun j _ _ _ => a.walk j _ _⟩

end Rack

/-- A bar has length k, chopped into steps of size 1/k!. -/
def span (k : ℕ) := k * k.factorial

/-- Number of steps to advance duration t. -/
def count (k : ℕ) (t : ℚ) : ℕ := ⌊t * k.factorial⌋₊

abbrev Keys (n k : ℕ) := Fin n × Fin (span k)

variable {n : ℕ}

/-- Chips of segments sliced by vertex. -/
def sectionAt (k : ℕ) (t : ℚ) (b : Fin n → ℕ) (s : Vtx n) : Finset (Keys n k) :=
  Finset.univ.filter fun j =>
    s j.1 = true ∧ b j.1 ≤ j.2.val ∧ j.2.val < b j.1 + count k t

/-- Rail data (one for each year). -/
structure Rail (M : Machine I) (n : ℕ) where
  k : I → ℕ
  rack (i : I) : Rack M i (Keys n (k i))

open Filter

variable {D ι : Type}

namespace Rail

variable (a : Rail M n)

def all (i : I) : Tokens := (a.rack i).all

def slice (t : ℚ) (b : I → Fin n → ℕ) : Motion M n :=
  fun i => (a.rack i).hop (sectionAt _ t (b i))

structure Licit (L : Loom M D ι) (θ : ℚ → Entry I D) (r : Region M) : Prop where
  usage : Usage L.U L.st.K L.st.F L.roles a.all
  grows : Tendsto a.k L.U.f atTop
  sound : ∀ᶠ i in L.U.f, (a.rack i).Sound
  width : ∀ᶠ i in L.U.f, ∀ j,
    ((a.rack i).word j).width = mesh (a.k i) • (θ 1).year i
  support : ∀ᶠ i in L.U.f, ∀ j w,
    (M.bench i).s.Supports (r i) ((a.rack i).grab j w).arr
  guard : ∀ᶠ i in L.U.f, ∀ j w, L.guard.accepts i ((a.rack i).grab j w)
  motion (t : ℚ) (ht : 0 < t) (b : I → Fin n → ℕ) :
    (∀ᶠ i in L.U.f, ∀ j, b i j + count (a.k i) t ≤ span (a.k i)) →
      ∀ m : Motion M n, (∀ᶠ i in L.U.f, m i = a.slice t b i) → L.motion (θ t) m

end Rail

/-- Lattice side length for a grid on n+1 axes (last coordinate constrained). -/
def side (n k : ℕ) := span k / (4 * (n+1)) + 1

/-- Shift to put the center at total label zero. -/
def center (k : ℕ) := span k / 2

/-- Rail survey data to make a rank-one line. `anchor` is a token word
to compensate total width at the center. -/
structure Grid (M : Machine I) (n : ℕ) extends Rail M (n + 1) where
  anchor : I → Tokens
  aux : ∀ i, M.N i

namespace Grid

variable (g : Grid M n)

def whole (i : I) : Tokens := g.all i ∪ g.anchor i

structure Licit (L : Loom M D ι) (θ : ℚ → Entry I D) (r : Region M) : Prop
    extends g.toRail.Licit L θ r where
  anchor : Usage L.U L.st.K L.st.F L.roles g.anchor
  disj : ∀ᶠ i in L.U.f, Disjoint (g.all i) (g.anchor i)
  compensates : ∀ᶠ i in L.U.f,
    (g.anchor i).width + center (g.k i) • mesh (g.k i) • (θ 1).year i = 0
  rank : ∀ᶠ i in L.U.f, (M.bench i).rank (g.aux i) = ((side n (g.k i) : ℝ)^n)⁻¹
  region : ∀ᶠ i in L.U.f, r i ≤ L.region i

end Grid

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
