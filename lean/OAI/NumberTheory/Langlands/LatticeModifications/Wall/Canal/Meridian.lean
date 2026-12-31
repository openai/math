module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Raw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Chord

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Ordnance Lamp Filter
variable {R : Roster} {S S' : Shape R}
  {A : Ordnance S} {B : Ordnance S'}
  {σ τ : Type} [Finite σ] [Finite τ]
  {b : (mate A B).ChartBook σ} {a : A.ChartBook τ}
  {g : Chord (mate A B) σ A τ}

abbrev Sail {Y : (mate A B).Rig} {X : A.Rig}
    (g : Chord (mate A B) σ A τ) (y : b.shelf.Active Y) (x : a.shelf.Active X) :=
  (b.quote Y y).Leg (a.quote X x) g.call g.width

/-- Criterion for canonical fee pull via chord. -/
def Meridian (c : Current S S')
    {Y : (mate A B).Rig} {X : A.Rig} {y : b.shelf.Active Y} {x : a.shelf.Active X}
    (k : Sail g y x) : Prop :=
  Traces X.M Y.M X.r.scan Y.r.scan c.link k.map.fee

structure Passage (b : (mate A B).ChartBook σ) (a : A.ChartBook τ)
    (g : Chord (mate A B) σ A τ) (c : Current S S') : Prop where
  probed : Probed A
  flows : A.D.Stone → Flows c
  casts (Y : (mate A B).Rig) (y : b.shelf.Active Y) :
    ∀ᶠ X : A.Rig in atTop, ∀ x : a.shelf.Active X, ∃ k : Sail g y x, Meridian c k

variable [ChartedAPI R.k] {c : Current S S'}

lemma Passage.same (p : Passage b a g c) {X : A.Rig}
    {O : Layer S'} {T : Trait S'} {N : Model O T} {q : Scan A.D O.reed}
    (v : N.Valid) {f g'} (h : Traces X.M N X.r.scan q c.link f)
    (k : Traces X.M N X.r.scan q c.link g') :
    f = g' := by
  have := p.probed
  exact Canal.same v p.flows h k

lemma Passage.unique (p : Passage b a g c)
    {Y : (mate A B).Rig} {X : A.Rig} {y : b.shelf.Active Y} {x : a.shelf.Active X}
    {k l : Sail g y x} (h : Meridian c k) (j : Meridian c l) : k = l := by
  have f : k.map.fee = l.map.fee := p.same Y.nice.toValid h j
  have w : k.map.base = l.map.base := k.base.trans l.base.symm
  cases k with | mk m => cases l with | mk n =>
    cases m; cases n
    dsimp only at f w
    cases f; cases w
    rfl

variable {Y Y' : (mate A B).Rig} {X X' : A.Rig} {y : b.shelf.Active Y} {y' : b.shelf.Active Y'}
  {x : a.shelf.Active X} {x' : a.shelf.Active X'} {k : Sail g y x}

lemma Passage.square (p : Passage b a g c)
    {l : Sail g y' x'} (h : Meridian c k) (j : Meridian c l)
    (i : Y.Arrow Y') (r : X.Arrow X') :
    r.transplant.fee.comp k.map.fee = l.map.fee.comp i.transplant.fee :=
  p.same Y.nice.toValid
    (Traces.high h X.nice.toValid (slip r))
    (Traces.low j Y'.nice.toValid (slip i))

lemma Passage.right (p : Passage b a g c)
    {l : Sail g y x'} (h : Meridian c k) (j : Meridian c l)
    (r : X.Arrow X') :
    r.transplant.fee.comp k.map.fee = l.map.fee :=
  p.same Y.nice.toValid (Traces.high h X.nice.toValid (slip r)) j

lemma Passage.left (p : Passage b a g c)
    {l : Sail g y' x} (h : Meridian c k) (j : Meridian c l)
    (i : Y.Arrow Y') :
    k.map.fee = l.map.fee.comp i.transplant.fee :=
  p.same Y.nice.toValid h (Traces.low j Y'.nice.toValid (slip i))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
