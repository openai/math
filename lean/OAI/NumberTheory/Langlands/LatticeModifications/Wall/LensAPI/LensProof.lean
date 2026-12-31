module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SageLens
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.FlowProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Sea
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Bay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space

variable (R : Roster)
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k]
  [Crossing R.p R.k R.n R.E] [AngleLaw R]
  [ECyAPI R.k] [ChartDimAPI R.k]
  [CycleAPI R.k] [CarrierAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k]
  [SlipstreamAPI R] [RiseAPI R] [Brooke.Bay R]

theorem LensAPI.make : LensAPI R where
  lens {S r _ _ _ l _ _ _ p _ k _} wave lit w := by
    have v := lit.polarized.toValid
    have h := wave.reflux
    have wp := wave.proper w
    obtain ⟨c,d⟩ := wave.reeds.size k
    obtain ⟨θ,u,e⟩ := h.sea v (Brooke.Bay.strand ..)
    refine ⟨_,_,e,?_,rfl,?_⟩
    · intro _
      refine (ECy.eval_push wp c.chart (.id_horiz _) _).trans ?_
      exact (congrArg _ e).trans (wave.spray w)
    · intro O _ N a ha hv
      have : NeZero O.level := ⟨hv.high.ne'⟩
      have : NeZero (Layer.plain S l).level := (inferInstance : NeZero l)
      refine ⟨⟨_, S.forgetOp_degree _, ?_⟩, ?_⟩
      · intros; rw [Op.chain, (S.sound_forget _).eval]
      intro β hr
      have hl := NeZero.pos (Layer.plain S l).level
      have rise := a.layer.rises v.layer hv.layer hl
      have f := Model.flow a rise v hl h.surface.charted h.surface_dim u ha hv hr
      exact ⟨f, f.post a rise h.surface.charted h.surface_dim hr w.bed c.charted d wp⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
