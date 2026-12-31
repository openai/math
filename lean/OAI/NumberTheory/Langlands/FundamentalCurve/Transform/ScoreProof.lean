module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Score
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.Sundial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
import OAI.NumberTheory.Langlands.Profile.Mass

/-! # Wrapper proof -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Transform

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}
  {c : Bool}

private theorem unique_move (h : Facts l s c) (tape : WireClass.all.HasTape t)
    {m f g i} (mv : (here s c).Move (here s c) l m f g i)
    {w} (ok : l.SlotOK w f) (ok' : l.SlotOK w g) :
    (here s c).moveSlot (here s c) l m w f g = i w := by
  let S := here s c
  have moves : S.Moves S l m f g := ⟨_,mv⟩
  have hf := h.all.ok ok
  have hg := h.all.ok ok'
  obtain ⟨v,hv⟩ := exists_gt (max w f.mass)
  obtain ⟨le,b⟩ := max_lt_iff.mp hv
  have a := h.mover.slots.valid
  have hf' := a.mono hf le.le
  have hg' := a.mono hg le.le
  have nn := f.mass_nonneg.trans b.le
  have ep := h.mover.slots.eval_epic h.ambient hf' b (tape nn)
  have top : S.moveSlot S l m v f g = i v :=
    (m.exactC.map_epic ep).cancel.mp ((moves.move.eval _ hf' hg' nn).trans (mv.eval _ hf' hg' nn).symm)
  obtain ⟨p,hp⟩ := a.infinite.nonempty
  refine (a.rad_monic hp hg le.le).cancel.mp ?_
  exact (moves.move.rad hf hg hp le.le).symm.trans
    ((congrArg (_ ≫ₐ ·) top).trans (mv.rad hf hg hp le.le))

private theorem score [T2Space G] [SecondCountableTopology G]
    [Apogee.API] [Jet.PacketAPI] [OptimizationAPI] [Resolutions] [RegularResolutionAPI]
    (h : SlotSetup l s) (hc : c = true → R.FormComplete) : Score l s c := by
  have f := TransformAPI.facts h c hc
  have opt := h.good.optimizerLaws
  have a := f.mover.slots
  have ctx : (here s c).MoveContext (here s c) l := ⟨a,a,f.ambient,h.hasTape⟩
  refine {
    toFacts := f
    setup := h
    gradeMem := opt.D_mem
    act := fun p z => opt.D_eval z p
    regular := opt.D_regular
    scale := opt.D_scales
    good := opt.D_regular.horiz_good c hc
    neutral := fun hw => h.hasTape hw
    given := f.ambient.valid
    box_kernel := fun B _ _ ok le => ?_
    on_stage := a.valid
    on_scope := f.all.ok
    eval_kernel := fun ok hw n => ?_
    eval_epic := fun ok => a.eval_epic f.ambient (f.all.ok ok)
    eval_rad := fun ok hp hw le => a.eval_rad f.ambient (f.all.ok ok) hp hw le
    eval_res := a.eval_res f.ambient
    moved := HStage.Moves.move
    agrees := fun mv => unique_move f h.hasTape mv
    moved_res := fun x y => x.covers_res y ctx
    moved_grade := fun x y => x.covers_inc y ctx
    constants := fun ok => ⟨(Apogee.hand f ok).iso⟩ }
  · rw [f.ambient.valid.boxMap_ker B ok le]
    exact (ok.regular B _).fiber_sat
  · have := basedFibers
    exact ⟨_,a.realize_evalFiber f.ambient h.toSetup.packetLaws (f.all.ok ok) hw n,rfl⟩

public theorem slotTheorem [Apogee.API] [Jet.PacketAPI] [OptimizationAPI]
    [Resolutions] [RegularResolutionAPI] : SlotTheorem where
  score h _ hc := score h hc

end OAI.NumberTheory.Langlands.FundamentalCurve.Transform
