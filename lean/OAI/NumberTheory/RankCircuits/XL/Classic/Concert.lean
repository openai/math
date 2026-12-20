module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Stages
public import OAI.NumberTheory.RankCircuits.XL.Classic.Match

/-! The strong upgrade signature. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

class Concert : Prop where
  upgrade {A : Atlas} : A.Pervasive → A.WeakMod → A.Strong

end OAI.NumberTheory.RankCircuits.XL.Classic
