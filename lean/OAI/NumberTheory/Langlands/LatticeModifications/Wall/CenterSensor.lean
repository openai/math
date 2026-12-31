module

public import OAI.NumberTheory.Langlands.LatticeModifications.Root
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPostmark
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reel

/-!
# Reading postmarks above the Q leaf
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory Mint

variable {R : Roster} {S : Shape R} {q : Eon} {r : ℕ}

def Eon.Valid.address (h : q.Valid S r) (i : R.I) :
    h.piece i ⟶ (ball R.p R.k R.n R.E r).space :=
  pb.fst .. ≫ pb.snd .. ≫ bounded.last ..

namespace Shape.Center.Latch

variable [ReelBase R]
variable {c : S.Center} {T : Trait S} {n : ℕ+}
variable (L : c.Latch T n)
variable (h : q.Valid S r) (k : L.level ≤ q.l)

abbrev Snode := L.cloak.S.node h c.i k Unit
abbrev Qnode := L.cloak.Q.node h c.i k Unit
abbrev Ynode := L.M.lug.node h c.i k Unit

abbrev Sview := L.cloak.S.view h c.i k Unit
abbrev Qview := L.cloak.Q.view h c.i k Unit

structure Sensor where
  zone : Postmark R.p R.k R.n R.σ r → Set (L.Qnode h k).space.Pt
  clopen (z) : IsClopen (zone z)
  stable (z) : (L.Qnode h k).gd.Stable (zone z)
  union : ⋃ z, zone z = (L.Qnode h k).cap
  cap : IsClopen (L.Qnode h k).cap
  read (z) (y : (L.Qnode h k).space R.home) :
    point y ⊥ ∈ zone z ↔ ∃ d, palette.Picked ((L.Qview h k).f.app y) d () ∧
      (h.address c.i).app d = (z.peg ≫ bounded.last ..).app ()

end Shape.Center.Latch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
