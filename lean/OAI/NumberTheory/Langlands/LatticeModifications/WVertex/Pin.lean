module

public import OAI.NumberTheory.Langlands.LatticeModifications.WVertex.Move
public import OAI.NumberTheory.Langlands.LatticeModifications.Tramline.Boarding
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RasterOps
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# A single grid determines the vanishing record

For Exchange (`contraction`:672) we want to know that the readings are on
records pinned by their positive evaluations (`contraction`:257). Here is
even a criterion via just one of the grids used in measuring b.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WVertex

open Pair _root_.CategoryTheory
open scoped Ac

set_option autoImplicit false

section
variable {ι : Type} {d : ι → ℕ} {p : Panel d} [Finite ι]
    {C : TriCat.{0}} {E : Ac.{0}} [Abel E]
    (r : Raster p C E) {b : Budget}
    {X Y W : C.ac} {f : Mor X W} {g : Mor Y W}

/-- Raster-level determination by measurements, for arrows into a common target.
Here `Pos` refers to concentrations at each view. -/
theorem via_raster (ok : (r.screen b).grid.Good)
    (x : r.Pos X) (y : r.Pos Y) (w : r.Pos W)
    (mf : ∀ i, ((r.view i).map f).Monic)
    (mg : ∀ i, ((r.view i).map g).Monic)
    (same : ∀ i, ((r.view i).map f).range = ((r.view i).map g).range) :
    ∃ e : IsoA X Y, e.hom ≫ₐ g = f := by
  have hw := (r.pos b _).mpr w
  refine ok.mono_iso ⟨(r.pos b _).mpr y, hw, fun l ↦ ?_⟩
    ⟨(r.pos b _).mpr x, hw, fun l ↦ ?_⟩ ?_
  · exact (bipro.monic_map_iff (fun i ↦ (r.view (Panel.entry b l i)).map g)).mpr
      (fun _ ↦ mg _)
  · exact (bipro.monic_map_iff (fun i ↦ (r.view (Panel.entry b l i)).map f)).mpr
      (fun _ ↦ mf _)
  · intro l
    change (bipro.map (fun i ↦ (r.view (Panel.entry b l i)).map f)).range =
      (bipro.map (fun i ↦ (r.view (Panel.entry b l i)).map g)).range
    simp only [bipro.range_map, same]

end

open Oriel

open DG Lab in
private lemma recover_of_iso
    {ι κ : Type} {L : Lab ι} {M : Lab κ}
    {A : Scene L} {c : Seal.Mode} {V : Lab.Venue M} {p : Route ι κ}
    {r : A.seed.Rep V.C.Obj}
    {w : A.seed.Obj} {Z : V.C.Obj} {b : Z ⟶ r.obj w}
    {X Y : (A.sec c).C.Obj} {g : Y ⟶ (A.gen c).obj w}
    (h : Recover A c V p r w b g) (e : X ≅ Y)
    {f : X ⟶ (A.gen c).obj w} (comm : e.hom ≫ g = f) :
    Recover A c V p r w b f := by
  obtain ⟨F, t, i, d, h⟩ := h
  refine ⟨F, t, i, F.h.mapIso e ≪≫ d, ?_⟩
  rw [← comm, Functor.map_comp, Category.assoc, h, Iso.trans_hom,
    Category.assoc, Functor.mapIso_hom]

open Emission Supply PIT DG Pair.Illum Exchange.Borealis

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}
    [Serre.Available.{0}]
    {F : Face} {a z : ℚ} {t : XP.Narrow (f.years I)} (k : Assay t U F a m z)
    [Db.Law] {c : Seal.Mode} {wide : Qty → Prop} {e : Spool f U}
    (Y : Bare e F m c wide) (i : Y.Eye)

local notation "v" => Y.focus.Γ i.p

/-- Criterion at one width, via the positive reading. -/
structure Reads {Z : Y.O.C.ac} (d : Mor Z Y.O.seed) : Prop where
  above : Above (v) 0 Z
  below : Below (v) 0 Z
  mono : ((v).map d).Monic
  range : (Y.lens.read i).inv.push ((v).map d).range =
    (f.see U).sub (token k (Y.focus.rootSlate i))

variable {k Y} {n : ℕ}

/-- Pinning `Wh` by measurements on a single grid. -/
theorem Profile.pin_band (P : Profile k Y) (table : EyeYear.Table t U F a m)
    (up : c.up) (hz : 0 ≤ z)
    {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
    (g : (Y.lens.album Y.scope).Band p)
    {b : Budget} (ok : (g.raster.screen b).grid.Good)
    (l : ∀ j, XP.Live F a (g.tile j).w z)
    {Z : Y.O.C.ac} {d : Mor Z Y.O.seed} :
    Wh t U F a m c c Y.O.root z d ↔ ∀ j, Reads k Y (g.tile j) d := by
  constructor
  · intro w j
    have m := P.atEye _ (l j) w
    exact ⟨m.source.above, m.source.below, m.mono, m.reads⟩
  intro h
  obtain ⟨Z', d', w⟩ := table.create up c Y.O.root z hz
  have m j := P.atEye _ (l j) w
  have iso : ∃ e : IsoA Z Z', e.hom ≫ₐ d' = d := by
    refine via_raster g.raster ok
      (fun j ↦ ⟨(h j).above, (h j).below⟩)
      (fun j ↦ ⟨(m j).source.above, (m j).source.below⟩)
      (fun j ↦ ⟨(m j).target.above, (m j).target.below⟩)
      (fun j ↦ (h j).mono)
      (fun j ↦ (m j).mono)
      (fun j ↦ (Y.lens.read (g.tile j)).inv_monic.push_injective
        ((h j).range.trans (m j).reads.symm))
  obtain ⟨e, eq⟩ := iso
  obtain ⟨a, r⟩ := w
  exact ⟨a, recover_of_iso r e.untri eq⟩

/-- Boarding case of `pin_band`. -/
theorem Profile.pin (P : Profile k Y) (table : EyeYear.Table t U F a m)
    (up : c.up) (hz : 0 ≤ z) (g : Tramline.Boarding Y n) (ok : g.booth.Good)
    (l : ∀ j, XP.Live F a (g.tile j).w z)
    {Z : Y.O.C.ac} {d : Mor Z Y.O.seed} :
    Wh t U F a m c c Y.O.root z d ↔ ∀ j, Reads k Y (g.tile j) d :=
  P.pin_band table up hz g.band ok.projects.good l

end OAI.NumberTheory.Langlands.LatticeModifications.WVertex
