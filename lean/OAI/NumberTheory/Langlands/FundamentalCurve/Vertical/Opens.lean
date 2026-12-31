module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.SceneMaps
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Tracks.PreOpen
import OAI.NumberTheory.Langlands.AF.DensityFull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI

/-!
# Geometry of a mode change
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

theorem bundle_full {R S : Arith} (m : Map R S) (hm : m.CutExact) (h : m.g.Full) :
    m.bundleAF.Full := by
  intro X Y f
  obtain ⟨u,hu⟩ := h ((m.bundle X).map (m.bundle Y) f)
  obtain ⟨g,r⟩ := (hm.integral_iff X Y m.faithfulC u).mp ⟨f,hu.symm⟩
  refine ⟨g,(m.bundle X).map_injective (m.bundle Y) ?_⟩
  rw [← hu,← r]
  exact m.bundle_map X Y g

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    {L : T.Level} {a : Mode}
    {b : Mode} {S : Scene y L a} {U : Scene y L b} (h : S.Good) (k : U.Good)

include h k

theorem Scene.Good.opens : S.Opens U := by
  intro ha f hf
  have g : f.g.IsEquiv := h.generates.generic.isEquiv f.exactG (fun X => by
      refine ⟨hf.map.faithfulG.sub_injective, fun q => ?_⟩
      obtain ⟨p,r⟩ := hf.cut_surjective h k X ((f.giso X).hom.push q)
      exact ⟨p,(f.giso X).hom_monic.push_injective r⟩)
    (k.generates.generic.of_iso f.gAI.symm)
  exact ⟨g.full,g.essSurj,bundle_full hf.map.toMap (hf.cutExact h k) g.full⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
