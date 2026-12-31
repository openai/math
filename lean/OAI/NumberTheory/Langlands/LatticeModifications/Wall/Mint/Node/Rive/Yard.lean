module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive.Ink
public import OAI.NumberTheory.Langlands.AG.StampThin
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.GD.Airy
public import OAI.NumberTheory.Langlands.AG.GD.Pixel
public import OAI.NumberTheory.Langlands.AG.GD.Cart
import OAI.NumberTheory.Langlands.AG.Charted.ChartNet
import OAI.NumberTheory.Langlands.AG.GD.TileRestriction
import OAI.NumberTheory.Langlands.AG.GD.FreshHull
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-! # Yard hypotheses and stamp dilution -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y Z : Node k}

structure Yard (X : Node k) : Prop where
  chart : Charted X.space
  airy : X.gd.Airy
  flat : Flat X.gd.src

variable [ChartedAPI k]

namespace Yard
variable (x : Yard X) (y : Yard Y)

include x in
lemma net : X.gd.CanNet := x.chart.net x.flat

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
  {s t : EStamp X.gd}

include x in
lemma perf : IsPerfect p X.space ∧ IsPerfect p X.gd.arr :=
  ⟨x.chart.isPerfect _, (x.airy.arr x.chart).1.isPerfect _⟩

def drop (e : EStamp X.gd) (n : ℕ) :=
  letI := (x.perf p).1
  letI := (x.perf p).2
  e.thin p n

lemma undrop (n) : ((x.drop p s n).pow (p^n)).Same s :=
  letI := (x.perf p).1
  letI := (x.perf p).2
  EStamp.pow_thin p s n

lemma range (n) : (x.drop p s n).supp = s.supp :=
  letI := (x.perf p).1
  letI := (x.perf p).2
  EStamp.thin_supp p s n

lemma same (h : s.Same t) (n) : (x.drop p s n).Same (x.drop p t n) :=
  letI := (x.perf p).1
  letI := (x.perf p).2
  h.thin p n

lemma pull (u : Map Y X) (n) :
    (x.drop p s n).pull u.map = y.drop p (s.pull u.map) n :=
  letI := (x.perf p).1
  letI := (x.perf p).2
  letI := (y.perf p).1
  letI := (y.perf p).2
  EStamp.pull_thin p s n _

lemma mul (n) :
    x.drop p (s.mul t) n = (x.drop p s n).mul (x.drop p t n) :=
  letI := (x.perf p).1
  letI := (x.perf p).2
  EStamp.thin_mul p s t n

end Yard
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive

end

/-! # The pixel of a stamp -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y Z : Node k}

variable {s t : EStamp X.gd}

lemma slit_range (s : EStamp X.gd) : Set.range (ptMap s.inc) = s.supp := by
  simp only [EStamp.supp,QIdeal.good,compl_compl]
  exact s.ideal.defines_zeros.pt_range

lemma slit_cart (s : EStamp X.gd) : (slit s).map.Cart := by
  refine GD.restrict_cart_of_point (f := s.ideal.zeros.ι) ?_
  rintro A a ⟨x,h⟩ ha
  change _ = x at ha
  subst x
  exact ⟨⟨_,(s.invariant.val a).symm.trans h⟩,rfl⟩

def plot (s : EStamp X.gd) : X.gd.Pixel :=
  ⟨s.supp,s.closed_supp,slit_range s ▸ (slit_cart s).range⟩

lemma blank_image {u : Map Y X} (red : Reduced Y.space)
    (h : Set.range (ptMap u.f) ⊆ s.supp) : Blank (s.pull u.map) := by
  rw [← slit_range] at h
  obtain ⟨g,hg⟩ := s.ideal.closedImm_zeros.exists_lift red u.f h
  intro A y
  change s.ideal.val (u.f.app y) = ⊥
  rw [← hg]
  exact (g.app y).2

abbrev lot (t : X.gd.Pixel) := X.restrict t.inc
abbrev visit (t : X.gd.Pixel) := X.fromRestrict t.inc

lemma blank_visit {t : X.gd.Pixel} (h : t.set ⊆ s.supp) :
    Blank (s.pull (visit t).map) :=
  blank_image t.reduced (t.range.subset.trans h)

abbrev Ink.read (i : Ink X) {t : X.gd.Pixel} (h : t.set ⊆ i.lining.supp) : (lot t).K :=
  i.val (visit t) (blank_visit h)

variable [ChartedAPI k]

lemma Yard.cart (x : Yard X) (t : X.gd.Pixel) : t.map.Cart :=
  (GD.tileBase x.chart (x.airy.arr x.chart).1).cart_red t.stable t.closed.isLocallyClosed

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive

end
