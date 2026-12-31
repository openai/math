module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Product
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Extract
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Shows.Tests
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Separation
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.SensorFrame
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Projects.Show
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.TapeClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Stair
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Projects.Cell
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Screen

/-!
# Packing the product of a Scene
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

open Cardinal
variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G]

variable {B : Base} [Ambient B.R]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}
variable {L : ℝ} {t : Tape B.P L}

variable [TangentAPI] [GermAPI] [Jet.VisibilityAPI] [Jet.MotionAPI] [Horizon.API]
variable [B.Valid] [SlopeTensor B.R]

open Scene

lemma castScene (read : ReadsAll B) (hd : IsCover B D) (hf : t.Full)
    (hc : t.uses ∈ cofinite)
    {C W : B.R.N} (st : Stage B D C) (press : Press C W)
    {v : Sight B.P D} (sync : Sync D v.γ v.θ) (s : Scene t C v) :
    Nonempty (Product D t) := by
  have rank := s.glass_rank press.one
  have neutral : (glass W C).Neutral := B.R.neutral_ofN _
  obtain ⟨l, p⟩ := (s.frame press st.unit hd sync st).projects
  have ht := s.amp_valid press.one
  have showing := p.shows ht
  have full := (TapeMap.Change.amplify t neutral (by rw [rank]; norm_num)).full_iff.mpr hf
  refine ⟨⟨glass W C, neutral, rank, full, s.F.map l,
    inferInstance, ?_, showing.valid, ?_, ?_⟩⟩
  · infer_instance
  · intro H _ _ _ _ _ q hq E cover le
    have sep := showing.separation press hd sync st hq
    have valid := showing.valid.mono (fun _ h => h.post q hq)
    rw [Filter.eventually_map]
    have := s.countableFilter
    exact extract read cover ht hc valid sep (showing.tests ⟨cover, hq, le⟩ sync sep)
  · intro c I w f k E
    rw [Filter.eventually_map]
    exact p.forward (Compat.keep (Z := (I,w)) c k) E

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
