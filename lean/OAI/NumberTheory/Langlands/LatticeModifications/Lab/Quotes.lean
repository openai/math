module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.SplitAPI
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Price formula for splitting
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab

open Langlands
open Langlands.DG CategoryTheory _root_.Filter

variable {ι : Type} {L : Lab ι}
  {I : Type} {U : UFrame I}
  {J : I → Type} {V : ∀ i, UFrame (J i)}
  {K : Type} {W : UFrame K}
  {s : Stack U V W L} {d : ℕ}

open Topology

namespace Catalog

variable [BookLaw] {A : I → Venue L} (h : (family U A).Stock d)
include h

theorem Stock.fare_row {z} (hz : z ∈ L.ctube)
    (x : (family U A).bup.pre.Obj) :
    Tendsto (fun i => (A i).P.fare z (x.1 i)) U.f
      (𝓝 ((family U A).book.P.fare z ((family U A).bup.ob x))) :=
  (h.inPrint.fare hz x).congr (fun _ => bid_family ..)

theorem Stock.band_row
    (x : (family U A).bup.pre.Obj) {a b}
    (e : ∀ᶠ i in U.f, ((A i).P.price L.base).Ioc a b (x.1 i)) :
    ((family U A).book.P.price L.base).Ioc (a-1) b ((family U A).bup.ob x) := by
  have t := h.fare_row (L.tube_subset_ctube L.base_mem) x
  rw [h.inPrint.bench.fare_eq L.base_mem] at t
  have k (p)
      (hp : ∀ᶠ i in U.f, ((A i).P.price L.base).r p (x.1 i) = 0) :
      ((family U A).book.P.price L.base).r p ((family U A).bup.ob x) = 0 := by
    refine tendsto_nhds_unique (t.fare_r p) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hp,h.lot] with i b c
    have f : (A i).P.Bench d := c.bench
    erw [f.fare_eq L.base_mem]
    exact b.symm
  let P := (family U A).book.P.price L.base
  have g : P.Ge a ((family U A).bup.ob x) :=
    P.ge_iff_r.mpr fun p l => k p <| e.mono fun i u => by
      let Q := (A i).P.price L.base
      exact Q.ge_iff_r.mp (Q.high_ge u.1) p l
  exact ⟨g (by linarith), P.low_iff_r.mpr fun p l => k p <|
    e.mono fun i u => ((A i).P.price L.base).low_iff_r.mp u.2 p l⟩

end Catalog

namespace Stack

theorem exit {X : Type*} [TopologicalSpace X] {y : X}
    {f : K → X} {g : I → X}
    (h : ∀ᶠ i in U.f, Tendsto (fun j => f (s.r ⟨i,j⟩)) (V i).f (𝓝 (g i)))
    (w : Tendsto g U.f (𝓝 y)) : Tendsto f W.f (𝓝 y) := by
  apply tendsto_nhds.mpr
  intro t ht hy
  apply s.r.eventually_iff.mp
  rw [UFrame.eventually_bind]
  exact (h.and (w.eventually (ht.mem_nhds hy))).mono fun i l => l.1.eventually (ht.mem_nhds l.2)

theorem share (x : s.F.pre.Obj) : ∀ᶠ i in U.f, s.Share x i := by
  have h : s.flat.Bulk L.base x.1 := x.2
  obtain ⟨⟨a,b,e⟩,c,g⟩ := h
  have e' := (UFrame.eventually_bind U).mp (s.r.tendsto.eventually e)
  have g' := (UFrame.eventually_bind U).mp (s.r.tendsto.eventually g)
  exact (e'.and g').mono fun i z => ⟨⟨a,b,z.1⟩,c,z.2⟩

/-- Candidate nested family representing a flat object. -/
@[expose] def Piled (x : s.F.pre.Obj) (y : ∀ i, (s.R i).cat.Obj) : Prop :=
  ∀ᶠ i in U.f, ∀ h : s.Share x i, Nonempty ((s.R i).ob (s.piece h) ≅ y i)

theorem Link.piled (a : s.Link) : Piled a.x a.y.1 := by
  filter_upwards [a.iso] with i e h
  have := e h
  exact ⟨asIso (a.plug h)⟩

namespace Good
variable [BookLaw] (g : s.Good d)
include g

theorem nested : s.nested.Stock d := by
  have := g.outer
  have := g.flat.finite
  exact Catalog.family_stock (g.rows.mono fun i h => h.inPrint.bench)

variable {x : s.F.pre.Obj} {y : ∀ i, (s.R i).cat.Obj}

theorem stack_rows (w : Piled x y) {z} (hz : z ∈ L.ctube) :
    ∀ᶠ i in U.f,
      Tendsto (fun j =>
          (s.A (s.r ⟨i,j⟩)).P.fare z (x.1 (s.r ⟨i,j⟩))) (V i).f
        (𝓝 ((s.row i).book.P.fare z (y i))) := by
  filter_upwards [g.rows, share x, w] with i r h e
  rw [← (s.row i).book.P.fare_iso z (e h).some]
  exact r.fare_row hz (s.piece h)

theorem stack (w : Piled x y) : s.N.Bulk y := by
  have h : s.flat.Bulk L.base x.1 := x.2
  obtain ⟨⟨a,b,e⟩,c,m⟩ := h
  refine ⟨⟨a-1,b,?_⟩,c,?_⟩
  · have e' := (UFrame.eventually_bind U).mp (s.r.tendsto.eventually e)
    filter_upwards [g.rows, share x, w, e'] with i r h p u
    let P := (s.row i).book.P.price L.base
    have z := r.band_row (s.piece h) u
    exact ⟨P.high_iso z.1 (p h).some, P.low_iso z.2 (p h).some⟩
  · have m' : ∀ᶠ k in W.f, ((s.A k).P.fare L.base (x.1 k)).m ≤ c := by
      filter_upwards [m] with k m
      rwa [← Catalog.bid_family W s.A]
    have t := (UFrame.eventually_bind U).mp (s.r.tendsto.eventually m')
    filter_upwards [g.stack_rows w (L.tube_subset_ctube L.base_mem), t] with i e f
    change ((Catalog.family U (fun i => (s.row i).book)).bid L.base i (y i)).m ≤ c
    erw [Catalog.bid_family]
    exact le_of_tendsto e.fare_m f

theorem stack_fare {y : s.N.pre.Obj} (w : Piled x y.1) {z} (hz : z ∈ L.ctube) :
    s.flat.book.P.fare z (s.F.ob x) = s.nested.book.P.fare z (s.N.ob y) :=
  tendsto_nhds_unique (g.flat.fare_row hz x)
    (exit (g.stack_rows w hz) (g.nested.fare_row hz y))

theorem stack_neg {y : s.N.pre.Obj} (w : Piled x y.1)
    (h : s.F.kernel x) : s.N.kernel y := by
  have hz := L.tube_subset_ctube L.base_mem
  have m := tendsto_nhds_unique (g.flat.inPrint.fare hz x).fare_m
    (show s.flat.Neg L.base x.1 from h)
  rw [g.stack_fare (y := y) w hz] at m
  have t := (g.nested.inPrint.fare hz y).fare_m
  rw [m] at t
  exact t

open scoped ZeroObject in
theorem extend (x : s.F.pre.Obj) : ∃ a : s.Link, a.x = x := by
  classical
  let y i := if h : s.Share x i then (s.R i).ob (s.piece h) else 0
  let e i (h : s.Share x i) : (s.R i).ob (s.piece h) ≅ y i :=
    eqToIso (by unfold y; rw [dite_eq_left h])
  have p : Piled x y := .of_forall fun i h => ⟨e i h⟩
  exact ⟨⟨x, ⟨y, g.stack p⟩, fun h => (e _ h).hom, .of_forall fun i h =>
    (e i h).isIso_hom⟩, rfl⟩

theorem quotes [SplitLaw] {z} (hz : z ∈ L.ctube) :
    s.flat.book.P.Quotes s.nested.book.P s.split.obj z z 1 := by
  refine ⟨one_pos, fun X => ?_⟩
  obtain ⟨x,⟨i⟩⟩ := g.flat.inPrint.valid.exists_rep X
  obtain ⟨a,rfl⟩ := g.extend x
  rw [one_smul, ← s.flat.book.P.fare_iso z i,
    ← s.nested.book.P.fare_iso z (s.split.h.mapIso i),
    s.nested.book.P.fare_iso z (g.computes.some.app a)]
  exact (g.stack_fare a.piled hz).symm

end Good
end Stack
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
