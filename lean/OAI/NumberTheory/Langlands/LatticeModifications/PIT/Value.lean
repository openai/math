module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Receipt

/-!
# Wire-value and receipts for packets

Packets have underlying values on wires, thus also in lamps.
More generally plates value them (on presentation of receipts).
No support or marking requirements at this level.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I : Type}

namespace Machine
variable (M : Machine I) (i : I)

abbrev base (t : Atom (M.N i) Grade) := t.val (M.R i)

def orient (t : Atom (M.N i) Grade) :
    Mor (M.V i (word t) ⊗ₒ t.aux) (M.base i t) := by
  classical
  exact (tBraid _ _).hom ≫ₐ
    (if h : deg (word t) = t.g then
      t.aux ◁ₐ ((congrArg (M.R i).v h).rec (aid _) :
        Mor (M.V i (word t)) ((M.R i).v t.g))
    else 0)

section
variable (p : Pkt (M.N i) Grade)

/-- Wire value in one year. -/
def wire := bipro fun j => M.base i (p.term j)

def into (j : p.idx) : Mor (M.base i (p.term j)) (M.wire i p) :=
  bipro.incl (fun k => M.base i (p.term k)) j
def off (j : p.idx) : Mor (M.wire i p) (M.base i (p.term j)) :=
  bipro.proj (fun k => M.base i (p.term k)) j

end

def fire {p q} (f : Mat (M.R i) (M.bench i).A p q) :
    (M.bench i).Arr (M.wire i p) (M.wire i q) :=
  ∑ j, ∑ k,
    (M.bench i).F.map (M.off i p j) ≫ₐ
      Ent.eval (f.at j k) ≫ₐ
      (M.bench i).F.map (M.into i q k)

variable {i}

abbrev value (p : Batch M.N) (i : I) := M.wire i (p i)

end Machine

variable {M : Machine I}

/-- Packet receipts. -/
abbrev Receipts (M : Machine I) (p : Batch M.N) := ∀ i : I, (p i).idx → Slip M i

def Receipts.Valid (U : UFrame I) {p} (r : Receipts M p) :=
  ∀ᶠ i in U.f, ∀ j, (r i j).Valid (word ((p i).term j))

/-- Raw packet value map through active arrows. -/
def MX.fire {p q} (f : MX M p q) (i : I) (k : M.Mask i) :
    (M.bench i).Arr (M.value p i) (M.value q i) :=
  M.fire i (f.val i k)

/-- Packet value in selected lamp. -/
abbrev glow (a : Lamps M) (p : Batch M.N) (i : I) := (a i).eval (M.value p i)

def MX.glow (a : Lamps M) {p q} (f : MX M p q) (i : I) (k : M.Mask i) :
    Mor (PIT.glow a p i) (PIT.glow a q i) :=
  (a i).eye.map (f.fire i k)

namespace Plate
variable {a : Lamps M} (P : Plate a)

/-- At an atom: signed plate, acting with auxiliary. -/
def atom (i : I) (t : Atom (M.N i) Grade) (r : Slip M i) :
    (a i).Cut (M.base i t) :=
  ((a i).eval.map (M.orient i t)).push
    ((a i).wr (P.signed i (word t) r) t.aux)

/-- At a packet year. -/
def packet (i : I) (p : Pkt (M.N i) Grade) (r : p.idx → Slip M i) :
    (a i).Cut (M.wire i p) :=
  Finset.univ.sup fun j =>
    ((a i).eval.map (M.into i p j)).push (P.atom i (p.term j) (r j))

/-- Receipt value for a batch. -/
def claim {p} (r : Receipts M p) (i : I) : Sb (glow a p i) :=
  P.packet i (p i) (r i)

end Plate

/-- One lamp and mask selection. -/
structure Viewer (M : Machine I) where
  lamp : Lamps M
  mask : ∀ i, M.Mask i

abbrev Viewer.obj (v : Viewer M) (p : Batch M.N) (i : I) := glow v.lamp p i

def Viewer.map (v : Viewer M) {p q} (f : MX M p q) (i : I) :
    Mor (v.obj p i) (v.obj q i) := f.glow v.lamp i (v.mask i)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
