module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Link
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.District

/-!
# Palette descent across recut: geometric output
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint

variable {R : Roster} [ReelBase R]

namespace Eon.Valid

variable {S T : Shape R} {q r : Eon} {a b : ℕ}
  (lo : q.Valid S a) (hi : r.Valid T b) (i : R.I)
  {Y : Node R.k}

abbrev ground {q : Eon} (h : q.Valid S a) (i : R.I)
    (m : Y.Map (h.node i Unit)) :
    Y.space ⟶ S.atlas q.l :=
  m.f ≫ (h.reed i Unit).base

abbrev grounded (h : q.Valid S a) (i : R.I) (m : Y.Map (h.node i Unit)) :
    GD.Map Y.gd (S.gd q.l) (h.ground i m) :=
  m.map.trans (h.reed i Unit).e.map

/-- Geometric legs and badge behavior for a recut palette span.
Domain `Y` is already the roof-cover node (and if necessary should be
restricted first). The lower leg `low` lies strictly over `F`
but need not be strict as a node map on supports.

`shift` has Dye.Reads orientation. -/
structure Palm
    (dot : ∀ {A : R.Alg}, Badge S A → Badge T A → Prop)
    (shift : ℤ)
    (high : Y.Map (hi.node i Unit))
    {f : Y.space ⟶ S.atlas q.l}
    (F : GD.Map Y.gd (S.gd q.l) f) where
  low : Y.Map (lo.node i Unit)
  over : lo.ground i low = f
  arr : (lo.grounded i low).arr = F.arr
  linked {A : R.Alg} [PerfectRing A R.p] (hA : IsField A)
      (y : Y.space A) {c : Badge S A} {d : Badge T A}
      (c_over : c.low _ = f.app y)
      (d_over : d.low _ = (hi.ground i high).app y)
      (h : dot c d) :
    lo.Link hi i 1 some (low.f.app y) (high.f.app y) c d ∧
      ∀ p, d.sector i p = c.sector i p + shift

end Eon.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
