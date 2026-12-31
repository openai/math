module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallpaperCheck.Window
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallRainy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Watch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
import OAI.NumberTheory.Langlands.AG.Charted.Reach
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lifeguard
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Space

variable {R : Roster}

public theorem WallpaperCheck.assemble (S : Shape R)
    [LandAPI S] [WetAPI R] (hw : S.Watch)
    (h : ∀ {D : Setting R} (r : Reed S), r.Valid → ∀ p : Scan D r,
      ∃ X : Screen D S, X.Valid ∧ X.level = r.level ∧
        ∃ m : X.toLayer.reed.Map r, OpenImm m.f ∧ m.Reads X.reading.scan p) :
    WallpaperCheck S where
  extend r hr := ⟨r.layer,WetAPI.layer hr,rfl,.down r,
    show IsIso r.openDry from inferInstance⟩
  recover _ ho := ⟨WetAPI.sp ho,WetAPI.recover ho⟩
  attain := h
  through _ y := hw.climb y
  all {D} X _ _ _ _ _ x y e := by
    obtain ⟨d,h⟩ := X.reading.surj x y e
    exact D.plaques.denseRange_diagram.exists_mem_open (X.reading.lc x y) ⟨d,h⟩
  lands {O _} M hv K _ _ _ := by
    have sr : O.generic ⊆ Set.range (ptMap M.map) := by
      intro t ht
      induction t using Pt.inductionField with | point L v =>
      obtain ⟨x,rfl⟩ := (hv.iso v (by
        intro p; rwa [Subsingleton.elim p ⊥])).exists
      exact ⟨point x ⊥,rfl⟩
    have s : Function.Surjective (ptMap M.map) := fun y =>
      closure_minimal sr hv.proper.universallyClosed.isClosed_range
        (hv.layer.habit.dense y)
    intro y
    obtain ⟨x,h⟩ := hv.charted.geo_reach hv.layer.charted s (O.spIncl.app y)
    exact ⟨⟨⟨x,y⟩,h⟩,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
