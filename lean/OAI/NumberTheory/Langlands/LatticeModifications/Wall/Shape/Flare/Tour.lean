module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portable
public import OAI.NumberTheory.Langlands.LatticeModifications.CenterWarp

/-!
# Properties of a flare used to bring a center charge to market
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare

variable {R : Roster} {S : Shape R}

structure Tour (f : S.Flare) : Prop where
  /-- The charge polynomial has the right degree. -/
  makerH : f.maker.Homog f.m
  /-- It is monic (in the negative cost variable). -/
  makerM : f.maker.Monic f.m
  /-- Leading horizontal moment and trace polynomial data. -/
  warp : f.seer.Warp f.m f.form f.scale
  /-- Valid normalization. -/
  scale_ne : f.scale ≠ 0
  /-- Compatible pricing through a change of setting, possibly lifting a seal. -/
  portable (A : Ordnance S) {E : Setting R} (v : E.View A.D) (c : f.Seal A.D) :
    ∃ c' : f.Seal E, ∀ n U, f.Portable A v c c' n U

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare
