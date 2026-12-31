module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Wave
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Grow
public import OAI.NumberTheory.Langlands.SageTight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backwash
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG

theorem WaveAPI.make (R : Roster)
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (Space.pt R.k)]
    [Crossing R.p R.k R.n R.E]
    [AngleLaw R] [CycleAPI R.k] [ChowPointAPI R.k] [ChartChow R.k] [ECyAPI R.k]
    [ChartDimAPI R.k]
    [CarrierAPI R.k] [FlatAPI R.k] [Brooke.Bay R]
    [PairProper R.p R.k R.n R.E] [CrossGap R.p R.k R.n R.E]
    [EulerOnAPI R.k] [EulerAPI R.k] [ChernAPI R.k]
    [SageExchange R] [AmpleAPI]
    [ChowModelAPI R.k] [GrassChowAPI R.k]
    [ChainOrientation R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
    [CrossWind R.p R.k R.n R.E] [∀ S : Shape R, S.ExhibitLaw]
    (s : Swell R) : WaveAPI R := by
  have flux {S : Shape R} {T : Trait S} {l : ℕ} [NeZero l]
      (M : Model (Layer.plain S l) T) (v : M.Valid) : M.Reflux :=
    Model.reflux M v s (by unfold Shape.rawDim; rw [neg_add']; exact S.atlas_strong _)
  refine ⟨flux, fun r => r.reeds, ?_⟩
  intro S r _ _ _ _ _ _ p e h vet _ k k'
  have a := r.reeds
  have v := flux _ h.polarized.toValid
  have b := (a.size k).1
  have := b.good
  have := v.surface.good
  exact {
    reeds := a
    reflux := v
    wakes := p.wake e h k k'
    proper w := w.proper a v
    grade w := push_grade ((w.proper a v).bproper_of_target b) v.grade
    spray w := w.spray v vet
    tight w := w.tight a v
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
