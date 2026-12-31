module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Tick
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Matrix

/-!
# Entry-square interface

Solved by Vial. Supplies the matrices for each billed family X.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum

set_option autoImplicit false
open scoped Ac

open PIT Supply Dust

variable {I : Type} {M : Machine I} {i : I} (t : Tick M i)

local notation "CellFamily" => (Tokens → Cell Badge)
local notation "Packet" => Pkt (M.N i) Grade

variable (X Y : CellFamily) (U : Cell Badge)

abbrev node (p : Packet) (j : p.idx) : (M.bench i).N :=
  (p.term j).aux ⊗ₒ t.w.v (X (word (p.term j)))

abbrev rows (p r : Packet) :=
  ∀ j k, (M.bench i).Arr (node t X p j) (node t X r k)

abbrev mass (p : Packet) := (M.bench i).rank (bipro (node t X p))

abbrev down {D E : (M.bench i).N} (g : Mor D (t.w.v U ⊗ₒ E)) (p : Packet) (j : p.idx) :=
  let P := word (p.term j)
  (M.bench i).F.map (append (p.term j).aux (Insert.one (t.w.mult (X P) U (Y P)) g))

def Across {p r : Packet} (f : rows t X p r) (f' : rows t Y p r) :=
  ∀ {D E} (g : Mor D (t.w.v U ⊗ₒ E)) (j k),
    (M.bench i).A.wr (f j k) D ≫ₐ down t X Y U g r k =
    down t X Y U g p j ≫ₐ (M.bench i).A.wr (f' j k) E

variable (ℓ : Lamp (M.bench i))

abbrev toll {p r : Packet} (f : rows t X p r) :=
  ℓ.eye.cost (matrix (node t X p) (node t X r) f)

structure Dial {p r : Packet} (f : Mat (M.R i) (M.bench i).A p r) where
  start (a) : rows t (t.start a) p r
  wide (a) : rows t (t.wide a) p r
  bead (j) : rows t (t.bead j) p r
  push (a) : Across t _ _ (t.push a) (start a) (wide a)
  pull (a j) : Across t _ _ (t.pull a j) (bead j) (wide a)
  cost {a q ε} : t.Paid a q ε → ∀ j : q.idx,
    ℓ.eye.cost (M.fire i (f.wl q)) =
      (M.bench i).rank (q.term j).aux * toll t _ ℓ (start a)

structure Dials : Prop where
  has {p r : Packet} (f : Mat (M.R i) (M.bench i).A p r) :
    t.Fits p → t.Fits r → Nonempty (Dial t ℓ f)
  rank {p a q ε} : t.Fits p → t.Paid a q ε → ∀ j : q.idx,
    (M.bench i).rank (M.wire i (q.mul p)) =
      (M.bench i).rank (q.term j).aux * mass t (t.start a) p

class DialLaw : Prop where
  dials {I : Type} {M : Machine I} {i : I} {t : Tick M i} {ℓ} :
    t.Good ℓ → Dials t ℓ

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum
