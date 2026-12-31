module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coax.Selvedge
public import OAI.NumberTheory.Langlands.LatticeModifications.Tramline.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch.WatchSoft
import OAI.NumberTheory.Langlands.LatticeModifications.Bask

/-!
# Official pencil at a boarding

At a bare station. Given agreement with an official reprint
(as for a `Receipt`) and price inputs as at Tramline, the
very boarding price displays on the reprint, with agreement
even on the band raster including edges.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coax

open _root_.CategoryTheory Probe DG
open Pair Pair.Illum Bonus FullTest Emission Supply
open Exchange.Borealis Licence
open scoped Ac

-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

private def ai {C D : DGCat.{0}} [Stable C] [Stable D] {F G : C.Obj ⥤ D.Obj}
    [F.Additive] (e : F ≅ G) :
    AI (acFunctor F) (@acFunctor _ _ _ _ G ((Functor.additive_iff_of_iso e).mp inferInstance)) :=
  ⟨fun X => acIso (e.app X), fun f => e.hom.naturality f.untri⟩

private theorem acSquare {C : DGCat.{0}} [Stable C] {A : Ac.{0}} (H : AF C.triCat.ac A)
    {a b c d : C.Obj} {x : a ⟶ b} {y : a ⟶ c} {z : b ⟶ d} {q : c ⟶ d}
    (h : x ≫ z = y ≫ q) :
    H.map x ≫ₐ H.map z = H.map y ≫ₐ H.map q := by
  erw [← H.map_seq, ← H.map_seq]
  exact congrArg H.map h

section

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {P : Port K T} {p : P.x.Buttons} {s : ℕ → ℕ} {π : (I → Tokens) → Prop}
    {σ : Type} {d : σ → ℕ} {r : Rule P d}

theorem WeakBound.free (h : WeakBound P π p s r) : WeakBound P FullTest.free p s r := by
  induction h with
  | day ok ready _ => exact .day ok ready trivial
  | cut j add k _ ih => exact .cut j add k ih

end

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode} {wide : PIT.Qty → Prop}
variable {x : Bare e F m c wide} {k : ℕ} (g : Tramline.Boarding x k)

abbrev dock (_ : Bare e F m c wide) : Port f.K (f.S.theme I) := ⟨f.years I,U,F,m⟩

lemma gilded (x : Bare e F m c wide) : x.focus.gauge.ink.Good 1 :=
  x.focus.ready.tails.toGood.withView x.finder.sharp.scale

variable {s : ℕ → ℕ} {π : (I → Tokens) → Prop}
  {d : (dock x).Extension} {z : (dock x).Sibling c d}
  (w : (dock x).Monitor s x.focus.gauge.ink π z)

variable [CanvasLaw]

structure Reboard (p : (stock (dock x) π).test.Pencil (one k) g.t.s) : Prop where
  display : g.price.Display (Probe.price _ x.focus.price (pt g.z)) (w.flame p).h
  agrees : g.band.raster.Agrees (g.p.draw display.exact x.focus.gauge.Y.H0)

theorem reboardDisplay [Test.RFLaw] (fuel : Fuel (F.degrees s) (stock (dock x) π).test)
    {n} (a : Tramline.Ready x n) (high : 0 < g.z.im)
    (r : Tramline.Receipt x.focus g.t g.z g.fee)
    (p : (stock (dock x) π).test.Pencil (one k) g.t.s) :
    g.price.Display (Probe.price _ x.focus.price (pt g.z)) (w.flame p).h := by
  have m := x.focus.ready.tails.metal
  have : Finite x.O.ι := inferInstanceAs (Finite F)
  exact (w.softly p m fuel a.bench).display a.bench r.redeem (fun _ => high) r.closed m

omit [Serre.Available] [Db.Law] [CanvasLaw] in
private theorem paste {C : Type} [SmallCategory C] {a b c d e f : C}
    {i : a ⟶ d} {j : b ⟶ e} {k : c ⟶ f}
    {x : a ⟶ b} {y : b ⟶ c} {z : d ⟶ e} {w : e ⟶ f}
    (h : i ≫ z = x ≫ j) (h' : j ≫ w = y ≫ k) :
    i ≫ (z ≫ w) = (x ≫ y) ≫ k := by
  rw [← Category.assoc,h,Category.assoc,h',Category.assoc]

private theorem reboardAgrees
    (h : Receipt (dock x) π s g.t.ruler) (ce : d.Certified)
    (b : TriCat.Exact (w.flame (h.issue g.t.calibr)).h) :
    g.band.raster.Agrees (g.p.draw b x.focus.gauge.Y.H0) := by
  obtain ⟨i,arr,-⟩ := h.agrees (gilded x) ce w x.finder.ready.chart
  let p := h.issue g.t.calibr
  let e (t) : x.focus.gauge.atEye (g.t.pencil.f.obj t) ≅ Light.trace (w.flame p) t :=
    i t ≪≫ (w.traceIso p t).symm
  let H := x.focus.gauge.Y.H0
  let l (j : g.p.Point) := ln k (g.p.grade j)
  refine ⟨fun j => (ai (e (l j))).post H, fun t m r s X => ?_⟩
  let c := g.p.cross t m r s
  exact acSquare H (paste (arr c X) (((w.sightIso p).inv.app X).naturality c))

/-- Agreement through a strict receipt at this boarding. -/
theorem reboard [Test.RFLaw] (fuel : Fuel (F.degrees s) (stock (dock x) π).test)
    {n} (a : Tramline.Ready x n) (high : 0 < g.z.im)
    (r : Tramline.Receipt x.focus g.t g.z g.fee)
    (h : Receipt (dock x) π s g.t.ruler) (ce : d.Certified) :
    Reboard g w (h.issue g.t.calibr) where
  display := reboardDisplay g w fuel a high r _
  agrees := reboardAgrees g w h ce _

end OAI.NumberTheory.Langlands.LatticeModifications.Coax
