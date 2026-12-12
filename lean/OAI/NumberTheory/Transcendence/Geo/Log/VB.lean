module

public import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
public import OAI.NumberTheory.Transcendence.Geo.QC.Defs
import OAI.NumberTheory.Transcendence.Geo.QC.Finite
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-! # The bundle of relative differentials for a strict smooth morphism -/

public section

namespace OAI.NumberTheory.Transcendence.LogFam

open AlgebraicGeometry CategoryTheory Topology Filter

variable {S : LogSch} (A : LogFam S)

lemma freeAt_of_strict {x : A.X}
    (h : ∀ᶠ y in 𝓝 x, (A.π.log.stalk y).IsStrict)
    (sm : A.π.hom.SmoothAt x) :
    A.diff.omega.FreeAt x (Fin (A.π.hom.rdim x)) := by
  obtain ⟨z,r,c⟩ := sm.exists_chart_raw
  refine ModSh.freeAt_iff_basis.mpr
    ⟨fun i y => (A.diff.stalk y).dx (z i y), ?_, ?_⟩
  · intro i
    exact A.diff.map_dx.regAt (A.X.regAt_𝒪.mpr (r i))
  · filter_upwards [c.eventually z r, h] with y c h
    exact ⟨A.strictBasis h c, A.strictBasis_apply h c⟩

lemma vb_of_strict (h : A.π.IsStrict) (sm : Smooth A.π.hom) : A.diff.omega.VB :=
  fun _ => (A.freeAt_of_strict (Eventually.of_forall h) (A.π.hom.smoothAt _)).vbAt

end OAI.NumberTheory.Transcendence.LogFam
