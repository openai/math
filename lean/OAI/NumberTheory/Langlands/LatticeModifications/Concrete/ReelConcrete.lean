module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tell

/-!
# Concrete choice of ReelLegend, relative to cycle/orientation data.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Set _root_.CategoryTheory AG Space

open Wall

variable (R : Roster) [ReelBase R]
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [MarkerOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E]

def tale : Prop :=
  ∃ _ : ReelLegend R, ∀ [TrayAPI R.p R.k R.n R.E] [BMLaws (Space R.k)] [CycleAPI R.k],
    ReelTap R ∧ ReelTrim R

scoped instance reelLegend : ReelLegend R := by
  classical
  exact if h : tale R then h.choose else ⟨fun _ _ _ => 0⟩

lemma legend_tale [TrayAPI R.p R.k R.n R.E] [BMLaws (Space R.k)] [CycleAPI R.k]
    (zar : ∀ S : Shape R, Zariski S.auxiliary) :
    ReelTap R ∧ ReelTrim R := by
  classical
  have h : tale R := by
    obtain ⟨L, h⟩ := tell R zar
    exact ⟨L, h⟩
  unfold reelLegend
  rw [dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
