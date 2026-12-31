module

public import OAI.NumberTheory.Langlands.ProtoAdd.ProtoDefs
public import OAI.NumberTheory.Langlands.Sq.Sq
public import Mathlib.Data.EReal.Operations

/-!
# Segments of arithmetic symbols

Segments (aka rational intervals) have induced degrees by subtraction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ProtoAdd

universe u

variable {G : Ac.{u}} [Abel G]

/-- Saturated subquotient relation. This will imply degree subtraction for all cuts. -/
structure Sat (P : ProtoAdd G) {X Y : G} (x : P.Sym X) (y : P.Sym Y)
    (q : Sq X Y) : Prop where
  rat : P.d (P.plus x y) q.rel ≠ ⊥
  left : P.d (P.plus x y) q.rel = P.d x q.hi
  right : P.d (P.plus x y) q.rel = P.d x q.lo + P.d y ⊤

/-- Saturated subquotients exist for all segments. -/
def Saturated (P : ProtoAdd G) : Prop :=
  ∀ {X Y : G} (x : P.Sym X) (q : Sq X Y),
    P.d x q.lo ≠ ⊥ → P.d x q.hi ≠ ⊥ → ∃ y, P.Sat x y q

/-- Segment (rational interval in a symbol). -/
structure Seg (P : ProtoAdd G) (Y : G) where
  X : G
  sym : P.Sym X
  q : Sq X Y
  lo : P.d sym q.lo ≠ ⊥
  hi : P.d sym q.hi ≠ ⊥

namespace Seg

variable {P : ProtoAdd G} {Y : G}

/-- Induced degree. -/
def d (s : Seg P Y) (U : Sb Y) : EReal :=
  P.d s.sym (s.q.pull U) - P.d s.sym s.q.lo

end Seg
end OAI.NumberTheory.Langlands.ProtoAdd
