module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rim
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Sparse
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Flow
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Resolve

/-! # Sparsity suffices to determine a record -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac Topology

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records)


variable {t U F a m} {b : x.Buttons} {s : ℕ → ℕ} (hb : t.Backed U F a m b s)
  {c z : Seal.Mode} {w : (x.scene U F m).seed.Obj} {y : ℚ} {B : (x.venue U c F m).C.Obj}
  {f : B ⟶ ((x.scene U F m).gen c).obj w}

-- Flows of seen price composites.
set_option backward.isDefEq.lazyProjDelta false

omit [Serre.Available] in
lemma Same.shifts {G H : Type*} [Category* G] [Category* H] {u v : G ⥤ H}
    (i : u ≅ v) {X Y Z : G} {f : X ⟶ Z} {g : Y ⟶ Z}
    (e : Same (v.map f) (v.map g)) : Same (u.map f) (u.map g) :=
  Same.cancel _ ((Same.of_iso _ _ i f).trans (e.trans (Same.of_iso _ _ i g).symm))

lemma promote {B' : (x.venue U c F m).C.Obj} {g : B' ⟶ ((x.scene U F m).gen c).obj w}
    (k : Wh t U F a m c z w y g)
    (e : Same f g) :
    Wh t U F a m c z w y f := by
  obtain ⟨i,rfl⟩ := e
  obtain ⟨hy,F,tk,j,u,q⟩ := k
  refine ⟨hy,F,tk,j,F.h.mapIso i ≪≫ u,?_⟩
  rw [F.h.map_comp, Category.assoc, q]
  exact (Category.assoc ..).symm


omit [Serre.Available] in
private lemma stick {G : Type*} [Category* G] {X Y : G} (i : X ≅ Y) : Mono i.hom :=
  inferInstance

include hb
theorem ofSparse [WhAPI] [CastLaw] [Service] [MonocleAPI] [OpenWater] [CanvasLaw]
    [HoodAPI] [HarborCore] [DayLaw] (hc : c.up) (hy : 0 ≤ y)
    (h : Sparse t U F a m c w y f) :
    Wh t U F a m c z w y f := by
  obtain ⟨_,g,j⟩ := WhAPI.exists_record hb hc z w y hy
  apply promote j
  obtain ⟨Y,r,good,frequent⟩ := h
  obtain ⟨_,_,_,k,-,high⟩ := (HoodAPI.hood hb).wheel
  have d := hb.choose_spec
  have pr := d.age.polished.toProduction
  let dsp := flowing c w k.cal.pencil pr high good (pr.valid.sightline c good).some
  refine (dsp.vivid _ _ pr k.covers).same
    (Exhibit.bright (dsp.has_slot hb) (j.carve hb)) ?_
  filter_upwards [high.eventually frequent,
    dsp.wide.eventually (upper_live d.age.nonempty d.lit.pos hy)] with u tests live
  obtain ⟨p,l,one,S,h,ok,a₀,valid,test⟩ := tests
  have lab := (dsp.pin.label u).trans l.symm
  have iso := (seenIso (K := F.cone) (m := c) (Y := Y)
    pr.rich.toRanked lab ((dsp.pin.rank u).trans one.symm)).some
  apply Same.shifts (dsp.through u ≪≫ iso)
  rw [port_width lab w] at live
  obtain ⟨_, _, yes⟩ := WhAPI.records hb j good S one live
  have : Mono (mark U F m c Y S w p h ok) := by
    change Mono ((S.iso w p h ≪≫ Y.up.mapIso (faceIso ((step x U).totalIso _ ok))).hom)
    exact stick _
  exact Same.cancel _ (test.trans (yes _ valid).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
