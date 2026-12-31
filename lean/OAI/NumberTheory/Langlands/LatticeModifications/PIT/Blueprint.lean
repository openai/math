module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Spool

/-!
# Blueprints of rail chips
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply

/-- Blueprint data for one grid.
* One dimension and width.
* Reserve batch `mark.getD 0` for all chips.
* Reserve the next batch for the anchor. -/
structure Blueprint where
  n : ℕ
  x : Qty
  mark : Option ℕ

abbrev Forge.blueprint {I} {M : Machine I} (p : Forge M) : Blueprint :=
  ⟨p.n,p.x,p.mark⟩

namespace Blueprint

variable (p : Blueprint)

def batch := p.mark.getD 0

open Classical in
/-- Clean the cell to stock a suitable footprint. -/
def pouch (F : Face) (l : Lane) (b j : ℕ) : Tokens :=
  (l.cell b j).filter fun t => ({t} : Tokens).Fits F ∧ ({t} : Tokens).Regular

def reserve (F : Face) (l : Lane) (j : ℕ) : Tokens :=
  pouch F l p.batch j ∪ pouch F l (p.batch+1) j

def size (k) := (p.n+1)*span k

/-- Largest refinement within budget n. -/
def cap (n : ℕ) :=
  Nat.findGreatest (fun k => ∀ i ≤ k, p.size i ≤ n) n.sqrt

def stitch (l : Lane) (j k i : ℕ) :=
  l.single p.batch j (mesh k • p.x) i

def markAt (F : Face) (l : Lane) (j i : ℕ) : Marker :=
  (l.marker F p.batch j).copy i

def chipAt (F : Face) (l : Lane) (j k i : ℕ) : Tokens :=
  if p.mark.isSome then p.stitch l j k i ∪ (p.markAt F l j i).word
  else p.stitch l j k i


abbrev index (k : ℕ) : Keys (p.n+1) k ≃ Fin (p.size k) :=
  finProdFinEquiv

def chip (F : Face) (l : Lane) (j k : ℕ) (a : Keys (p.n+1) k) :=
  p.chipAt F l j k (p.index k a).val

def total (k) := center k • mesh k • p.x

/-- Like `Lane.ammo`, in just the initial stock. This keeps the total
width cost small even counting individual tokens absolutely before
cancellation. -/
def briefAmmo (l : Lane) (b j : ℕ) (F : Face) (x : Col → ℚ) : Tokens :=
  Classical.epsilon fun A : Tokens =>
    A ⊆ l.makeCell b j (4 * (l.n + 1)) ∧ A.Fits F ∧
      (∀ t ∈ A, ∀ k d, t.kind ≠ .mark k d) ∧ A.width = x

def anchor (F : Face) (l : Lane) (j k : ℕ) :=
  briefAmmo l (p.batch+1) j F (-p.total k)

structure Supplies (F : Face) (l : Lane) (j : ℕ) (K : Kit) (k : ℕ) : Prop where
  chip_ok (a) : Forge.Chip p.x p.mark K F (p.reserve F l j) k (p.chip F l j k a)
  disj : Pairwise (fun a b => Disjoint (p.chip F l j k a) (p.chip F l j k b))
  anchor_inside : p.anchor F l j k ⊆ p.reserve F l j
  anchor_width : (p.anchor F l j k).width = -p.total k
  anchor_disjoint (a) : Disjoint (p.anchor F l j k) (p.chip F l j k a)
  chip_in (a) : p.chip F l j k a ⊆ l.cell p.batch j

end Blueprint

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
