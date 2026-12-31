module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll

/-!
# Paid authenticity: splitting swarms

Receipt r for a batch specifies a decomposition at each slot:
plain root and a coin for the rest. How can a payment over the
entire batch be witnessed, in terms of payments at roots?
By multiplying in these coins. They should be genuine changes
of wire coordinates — in air —
including on the **aggregate** (many summands).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter

namespace Split

set_option autoImplicit false

open Supply PIT
open scoped Ac Topology

variable {I : Type} {M : Machine I}
variable (s : Station I) (p : Lamps M)

abbrev aux (a : Batch M.N) (i : I) (j : (a i).idx) :=
  ((a i).term j).aux

variable {a : Batch M.N} (r : Receipts M a)

/-- Use no-op on already plain slots. -/
def Intact (r : Receipts M a) : Prop :=
  ∀ i j, (a.words i j).Plain →
    (r i j).root = a.words i j ∧
      HEq ((r i j).map (a.words i j))
        (aid ((M.bench i).F (M.V i (a.words i j))))

abbrev battery (i : I) (j : (a i).idx) :=
  M.V i (r i j).root

/-- Wire on the roots, with the slot auxiliaries. -/
abbrev roots (i : I) :=
  bipro (fun j => battery r i j ⊗ₒ aux a i j)

abbrev incl (i : I) (j : (a i).idx) :=
  bipro.incl (fun j => battery r i j ⊗ₒ aux a i j) j

/-- Root charge with auxiliary factors. -/
def charge (P : PIT.Plate p) (i : I) : (p i).Cut (roots r i) :=
  Finset.univ.sup fun j =>
    ((p i).eval.map (incl r i j)).push ((p i).wr (P.cut i (r i j).root) (aux a i j))

/-- Active transaction on wires. -/
abbrev Move := ∀ i, (M.bench i).Arr (roots r i) (M.value a i)

/-- Multiply through slot coins. -/
def Multiplies (f : Move r) : Prop :=
  ∀ᶠ i in s.U.f, ∀ j,
    (M.bench i).F.map (incl r i j) ≫ₐ f i =
      (M.bench i).A.wr ((r i j).map (a.words i j)) (aux a i j) ≫ₐ
        (M.bench i).F.map (M.orient i ((a i).term j) ≫ₐ M.into i (a i) j)

/-- Choose slips from slots, with markers. Vacuous for
an a.e. empty batch, but accepts any choice with a.e. matches. -/
def Select (m : Stamping a) (A : I → Tokens) (k : I → Marker)
    (u : ∀ i, Slip M i) : Prop :=
  ∀ᶠ i in s.U.f, ∃ j, A i = a.words i j ∧ k i = m i j ∧ u i = r i j

variable [Serre.Available.{0}]

abbrev active (f : Move r) :=
  (air s p).fuse.map (fun i => (p i).eye.map (f i))

/-- Exact import of prices, including on large direct sums. -/
structure Imports (f : Move r) : Prop where
  mult : Multiplies s r f
  iso : (active s p r f).IsIso
  push (P : PIT.Plate p) : (active s p r f).push ((air s p).fuse.cut (charge p r P)) =
    P.airClaim s r

/-- Voucher is vouched for all choices. -/
structure Vouches (x : Qty) (a : Batch M.N) : Prop where
  marking : ∃ m : Stamping a, Floats s x m
  intact : ∃ r : Receipts M a, Receipts.Valid s.U r ∧ Intact r
  imports (r : Receipts M a) : Receipts.Valid s.U r → ∃ f, Imports s p r f
  selectors (r : Receipts M a) (m : Stamping a) {A k u} :
    Receipts.Valid s.U r → Floats s x m → Select s r m A k u →
      OrdMark s x (fun i => (u i).root) k ∧
      Fits s (fun i => (u i).root) k (fun i => (u i).rest) ∧
      Credit s (fun i => (u i).fee) ∧ Vacant s p (fun i => (u i).fee)

end Split
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
