module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
public import OAI.NumberTheory.Langlands.BUP.Refs

/-!
# Splitting books

Arrow from the flat book to the nested book, with H⁰ computation
on arbitrary representatives.

The nested sampling frame maps to the flat one by a given reindexing;
needn't be an equivalence. Venue arrays pull back literally.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open DG CategoryTheory Filter

variable {ι : Type} {L : Lab ι}
  {I : Type} {U : UFrame I}
  {J : I → Type} {V : ∀ i, UFrame (J i)}
  {K : Type} {W : UFrame K}

/-- Split specification: the flat family, and the map from
the nested indices to its indices. -/
structure Stack (U : UFrame I) (V : ∀ i, UFrame (J i)) (W : UFrame K)
    (L : Lab ι) where
  r : (U.bind V).Reindex W
  A : K → Venue L

namespace Stack
variable (s : Stack U V W L)

abbrev flat := Catalog.family W s.A

abbrev row (i) := Catalog.family (V i) fun j => s.A (s.r ⟨i,j⟩)

abbrev nested := Catalog.family U fun i => (s.row i).book

abbrev F := s.flat.bup
abbrev R (i) := (s.row i).bup
abbrev N := s.nested.bup

structure Good (d : ℕ) : Prop where
  flat : s.flat.Stock d
  rows : ∀ᶠ i in U.f, (s.row i).Stock d
  outer : U.CI

def Share (x : s.F.pre.Obj) (i : I) : Prop :=
  (s.R i).Bulk fun j => x.1 (s.r ⟨i,j⟩)

abbrev piece {x : s.F.pre.Obj} {i} (h : s.Share x i) : (s.R i).pre.Obj :=
  ⟨_,h⟩

def pieceMap {x y : s.F.pre.Obj} (u : x ⟶ y) {i} (hx : s.Share x i) (hy : s.Share y i) :
    s.piece hx ⟶ s.piece hy :=
  (s.R i).speckles _ _ fun j => s.F.speck u (s.r ⟨i,j⟩)

@[simp] theorem pieceMap_speck {x y : s.F.pre.Obj} (u : x ⟶ y) {i}
    (hx : s.Share x i) (hy : s.Share y i) (j) :
    (s.R i).speck (s.pieceMap u hx hy) j = s.F.speck u (s.r ⟨i,j⟩) :=
  (s.R i).speck_speckles _ _ _ _

theorem pieceMap_comp {x y z : s.F.pre.Obj} (u : x ⟶ y) (v : y ⟶ z) {i}
    (hx : s.Share x i) (hy : s.Share y i) (hz : s.Share z i) :
    s.pieceMap (u ≫ v) hx hz = s.pieceMap u hx hy ≫ s.pieceMap v hy hz :=
  (s.R i).speck_ext (by intro j; simp only [pieceMap_speck, BUP.speck_comp]; rfl)

/-- Two representatives with rowwise match in the quotient,
on an outer-large set. -/
structure Link where
  x : s.F.pre.Obj
  y : s.N.pre.Obj
  plug {i} (h : s.Share x i) : (s.R i).ob (s.piece h) ⟶ y.1 i
  iso : ∀ᶠ i in U.f, ∀ h : s.Share x i, IsIso (plug h)

def Link.Aligned {s : Stack U V W L} (a b : s.Link) (u : a.x ⟶ b.x) (v : a.y ⟶ b.y) : Prop :=
  ∀ᶠ i in U.f, ∀ (ha : s.Share a.x i) (hb : s.Share b.x i),
    (s.R i).q.h.map (s.pieceMap u ha hb) ≫ b.plug hb = a.plug ha ≫ s.N.speck v i

/-- Plug-compatible comparison on arbitrary representatives. -/
structure Computes (p : s.F.cat ⟶ s.N.cat) where
  app (a : s.Link) : p.obj (s.F.ob a.x) ≅ s.N.ob a.y
  square {a b : s.Link} (u : a.x ⟶ b.x) (v : a.y ⟶ b.y) :
    a.Aligned b u v →
      p.h.map (s.F.q.h.map u) ≫ (app b).hom = (app a).hom ≫ s.N.q.h.map v

/-- The split arrow. -/
def split : s.F.cat ⟶ s.N.cat :=
  haveI : Nonempty (s.F.cat ⟶ s.N.cat) :=
    (Stable.zero (C := s.F.cat.bar ⤇ s.N.cat)).nonempty.map DMap.mk
  Classical.epsilon fun p => Nonempty (s.Computes p)

end Stack

/-- Existence law for splitting. -/
class SplitLaw : Prop where
  exists_computes {ι : Type} {L : Lab ι} {I : Type} {U : UFrame I}
    {J : I → Type} {V : ∀ i, UFrame (J i)} {K : Type} {W : UFrame K}
    {s : Stack U V W L} {d} :
    s.Good d → ∃ p, Nonempty (s.Computes p)

theorem Stack.Good.computes [SplitLaw] {s : Stack U V W L} {d} (g : s.Good d) :
    Nonempty (s.Computes s.split) :=
  Classical.epsilon_spec (SplitLaw.exists_computes g)

end OAI.NumberTheory.Langlands.LatticeModifications.Lab
