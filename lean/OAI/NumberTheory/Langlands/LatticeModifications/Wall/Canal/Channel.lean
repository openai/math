module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Helm

/-!
# Special-level selector map criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Ordnance Portico
variable {R : Roster} {S S' : Shape R} {A : Space R.k} {G : GD A} {n : ℕ}
  {r : Reed S} {l : Reed S'} {D : Setting R}

structure Channel (G : GD A) (r : Reed S) (S' : Shape R) (n : ℕ) where
  hi : A ⟶ r.Y
  lo : A ⟶ S'.atlas n
  upper : GD.Map G r.act.gd hi
  lower : GD.Map G (S'.gd n) lo

structure Hoist (C : Channel G r S' n) (dot : Bows S S')
    (p : Scan D r) (q : Scan D l) where
  le : (l.level : ℕ∞) ≤ n
  f : A ⟶ l.Y
  map : GD.Map G l.act.gd f
  base : f ≫ l.base = C.lo ≫ S'.forget le
  actor {B} (x : G.arr B) :
    (map.arr.app x).actor = Actor.lower le (C.lower.arr.app x).actor
  takes ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (x : A (CommAlgCat.of R.k K)) (i j d) :
    Meets dot i j →
    C.hi.app x = p.pick i d →
    C.lo.app x = (S'.forget le_top).app j.x →
    f.app x = q.pick j d

/-- Every geometric point has some pair of selectors. -/
def Flush (C : Channel G r S' n) (dot : Bows S S') (p : Scan D r) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (x : A (CommAlgCat.of R.k K)), ∃ i j d,
    Meets dot i j ∧ C.hi.app x = p.pick i d ∧ C.lo.app x = (S'.forget le_top).app j.x

variable {T : Trait S} {T' : Trait S'} {O : Layer S} {M : Model O T}
  {L : Layer S} {H : Model L T}
  {U V : Space R.k} {src : U ⟶ M.space} {v : V ⟶ H.space}

def channel (P : Arch M (.plain S' n) T' src) (s : Shift H v M src) :
    Channel (H.foyer v) L.reed S' n where
  hi := H.gate v ≫ H.special.map
  upper := (H.special.gd.restrictMap (H.gate v)).trans H.special.gdMap
  lo := s.sp ≫ P.sp ≫ P.recipient.special.base
  lower := s.spMap.trans (P.spMap.trans P.recipient.special.baseMap)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
