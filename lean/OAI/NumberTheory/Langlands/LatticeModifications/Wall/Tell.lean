module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTrim

/-!
# Assembling the legend
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space

variable (R : Roster) [ReelBase R]
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [TrayAPI R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E]
  [BMLaws (Space R.k)] [CycleAPI R.k]

lemma tell (zar : ∀ S : Shape R, Zariski S.auxiliary) :
    ∃ _ : ReelLegend R, ReelTap R ∧ ReelTrim R := by
  let L : ReelLegend R :=
    ⟨fun {S} _ _ h i e =>
      (EO.tint (h.band_support i Unit) (h.decoration_steady i)
        (S.trimPower i e)).comp <|
      (EO.pull (h.tap i Unit) (h.tap_cap i Unit)).comp
        ((h.height i).petal R.p R.k R.σ)⟩
  have tap : ReelTap R := by
    constructor
    intro S a q h i x
    have : S.trimPower i 0 = 1 := by simp [Shape.trimPower]
    change _ = EO.tint (h.band_support i Unit) (h.decoration_steady i) (S.trimPower i 0) _
    rw [this, EO.tint_one]
    rfl
  exact ⟨L,tap,⟨fun h i e x => by rw [← h.tap_petal]; rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
