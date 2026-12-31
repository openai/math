module
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm.Heat
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RasterOps
import OAI.CategoryTheory.Langlands.ExactChainBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Seeing
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.Obs
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Intrinsic exactness of tests

A Y-paid comparison runs along a direction with fee coordinate **zero**.
We cannot get the needed exactness via the Tube eligibility criterion.
Instead look before comparison with earned prices:

1. On the probe category itself, the same test yields a calibrated
   grid as in the frames theorem (Identity Display at intrinsic price).
2. In particular it satisfies the exactness test on positives.
3. This exactness part doesn't depend on price compatibility. It
   transfers back along the exact screen where the beamlet came from.

Thus every band in every beamlet on every ready Plate has the property.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis

open CategoryTheory.Langlands

open DG Emission Supply PIT Pair Pair.Illum Filter Rink
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open _root_.CategoryTheory Probe

section
variable {ι : Type} [Finite ι] {d : ι → ℕ} {p : Panel d}
variable {C D : TriCat.{0}} {E : Ac.{0}}

/-- Exactness on test grids travels through any exact comparison
that matches the test functors and differentials. -/
theorem follows [Abel E] {r : Raster p C E} {s : Raster p D E} {b : Budget}
    {F : C.Obj ⥤ D.Obj} (h : TriCat.Exact F)
    (a : ∀ i, AI (r.view i) (h.af.seq (s.view i)))
    (comm : ∀ t k j i X, (r.edge t k j i).app X ≫ₐ ((a _).app X).hom =
      ((a _).app X).hom ≫ₐ (s.edge t k j i).app (h.af X))
    (good : (s.screen b).grid.Good)
    (Z : C.ac) (pos : r.Pos Z) (t : p.Test) :
    ExactChain (fun k => bipro.matrix (fun j i => (r.edge t k j i).app Z)) := by
  have castZero (i : p.Point) (j : ℤ)
      (g : IsZeroA (obs (r.view i) (C.unpack Z) j)) :
      IsZeroA (obs (s.view i) (D.unpack (h.af Z)) j) :=
    g.of_iso (((a i).app _).trans
      ((s.view i).sampleIso (h.shift (C.unpack Z) j).some)).symm
  have test := good.tests ((s.pos b _).mpr (show s.Pos (h.af Z) from
    fun i => ⟨fun j hj => castZero i j ((pos i).1 j hj),
              fun j hj => castZero i j ((pos i).2 j hj)⟩)) t
  exact (ExactChain.iso_iff
    (fun k => bipro.iso fun i : t.Layer k => (a (t.pt i)).app Z)
    (fun k => matrix_natural _ _ _ _ fun j i => comm t k j i Z)).mpr test

end

theorem intrinsic [PricingAPI] {d pad : ℕ} {p : Pair.Plate d pad} {h : ℚ}
    (ready : p.Ready h) {C : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
    {A : DGCat.{0}} [Stable A] (Q : {q : Price A.triCat // q.Complete})
    {H : AF A.triCat.ac E} (zero : Q.val.Zeroth H)
    {F : C.Obj ⥤ (cat ℚ (one d) A).triCat.Obj} (ex : TriCat.Exact F)
    {r : Raster p.panel C E} (e : r.Agrees (p.draw ex H))
    (Z : C.ac) (pos : r.Pos Z) (t : p.panel.Test) :
    ExactChain (fun k => bipro.matrix (fun j i => (r.edge t k j i).app Z)) := by
  let S := p.draw (TriCat.exact_id _) H
  have good := ready.projects (P := Q) zero (.refl _)
    ((Price.Close.refl _).mono (by norm_num)) (Raster.agrees_refl S)
  obtain ⟨a,c⟩ := e
  exact follows (s := S) ex a c good.good Z pos t

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m} {e : Spool f U}
variable {g : Focus O} {a : O.Scope}

/-- A safe beamlet printed through a mount gives exact tests. Does not
require that the stencil route enters the tube. -/
public theorem ski [CanvasLaw] (v : Perspective g)
    (k : Mount e g) (r : Illum.Lens g) (oa : a.Open)
    {d pad} {p : Pair.Plate d pad} {h : ℚ} (ready : p.Ready h)
    (t : Beamlet O d) (safe : t.SafeOn a p) (q : p.panel.Test) :
    Warm.Ski ((k.setup r oa).mosaic (t.band r safe)) q where
  pass := (k.setup r oa).passes (v.prints t r safe) q
  exact Z pos := by
    have ex := TriCat.Exact.comp (DMap.exact g.gauge.look)
      (DMap.exact (t.pencil.light g.gauge.ink.metal))
    exact intrinsic ready g.price g.ready.tails.zeroth ex (r := (t.band r safe).raster)
      ⟨fun x => g.glass t.pencil (pt (p.grade x)),
        fun s l j i X => g.glass_ray t.pencil (p.cross s l j i) X⟩
      Z (fun _ => pos _) q

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis
