module

public import OAI.ArithmeticGeometry.Langlands.PlusSt.SplitFrame
public import OAI.NumberTheory.Langlands.FRep.LocalHT

/-! Split comparison frames for local geometric representations. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

open Module PlusSt

class SplitFrameAPI [PeriodRings] [PeriodRingModel] [FF.Theory] [FF.Theta]
    [PeriodRealization] : Prop where
  splitFrame {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal ℚ_[p])} (hX : X.LocalGeometric)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι (QpBar p) X)
    (τ : PEmbedding p ℚ_[p]) (w : ℕ) (h : ι → Fin (w+1))
    (ht : X.localHT τ = Finset.univ.val.map (fun i => -((h i).val : ℤ))) :
    Nonempty (SplitFrame w h (fun g : Gp p => LinearMap.toMatrix b b (X.ρ g)))

namespace FRep.LocalGeometric

export SplitFrameAPI (splitFrame)

end FRep.LocalGeometric
end OAI.NumberTheory.Langlands
