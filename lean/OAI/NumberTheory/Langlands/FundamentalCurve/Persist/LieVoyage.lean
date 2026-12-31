module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Voyage
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointLieRange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI
import OAI.NumberTheory.Langlands.Base.Preserves.TapeMatches

/-! Spectrum persistence at Lie level. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Persist

open ArithmeticIntersections Arith Topology Filter WireSys SubRightAct

variable {B C : Base} [B.Valid] [C.Valid] {m : Map B.R C.R}
  (h : m.Strong) (p : B.Preserves C m)

attribute [local instance] Forecast.totalKit

variable [LieRange] [TapeMap.PhaseAPI]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {d : PrimeMotion B.P G}

theorem lift_unique [HaveCanSpec]
    (level : d.IsLevel)
    (s : d.D.SpecPull (d.extend m C.P).D h (.id _))
    (c : (d.extend m C.P).D.Structured)
    (x : d.D.Pt) (y z : (d.extend m C.P).D.Pt)
    (e : d.D.pullSpec (d.extend m C.P).D m y = x)
    (e' : d.D.pullSpec (d.extend m C.P).D m z = x)
    (p : B.Preserves C m) :
    y = z := by
  obtain ⟨t,l,f,r⟩ := level.exists_witness
  have a := lie_weather f r
  have mm : m.Matches B.P C.P t.uses := (p.tape_matches h).mono (Set.subset_univ _)
  have k := TapeMap.LabelAPI.map mm a.tape a.label
  have a' := lie_weather (TapeMap.TapeAPI.full_map mm f) (TapeMap.PhaseAPI.phase_map mm r)
  refine a'.determination c y z ?_
  intro U u ε pos
  obtain ⟨b,_,mass,_,thin⟩ := a.small 0 U u ε pos
  refine ⟨b,mass,thin,((eventually_ge_atTop 0).mono ?_).frequently⟩
  intro w hw _
  have n : (t.T w).Neutral := a.hasTape hw
  have hp : d.D.sub.mem (X := n.inN) (l.kernel w b) := a.kernel_mem b hw n
  have wire : (l.map m C.P).kernel w b = h.wireEmb (X := n.inN) (l.kernel w b) := by
    rw [h.wireEmb_app]; exact k.kernel w b
  rw [wire]
  exact (s.wsp_of x y e hp).trans (s.wsp_of x z e' hp).symm

variable [LevelPersistenceAPI] [HaveLieSpectrum]
include p

omit [TapeMap.PhaseAPI] in
theorem lieVoyage (level : d.IsLevel) : Voyage d.D (d.extend m C.P).D h :=
  let l := (LevelPersistenceAPI.extend h p _ level).1
  ⟨HaveLieSpectrum.structureLie level, HaveLieSpectrum.structureLie l,
    lie_bright level, lie_bright l, (LevelPersistenceAPI.extend h p _ level).2.maps⟩

theorem lie [BasedLiftAPI false] [HaveCanSpec] (level : d.IsLevel) :
    Persistent d.D (d.extend m C.P).D h (.id _) := by
  have j := lieVoyage h p level
  have s : d.D.SpecPull (d.extend m C.P).D h (.id _) := j.spec (by
    rw [comp_id]; exact (LevelPersistenceAPI.extend h p _ level).2)
  refine ⟨s,?_⟩
  intro y z n e
  have ny : ¬ y.IsGeneric := fun g ↦ n (by
    rw [Point.isGeneric_iff.mp g,s.generic]; exact Point.isGeneric_generic)
  have nz : ¬ z.IsGeneric := fun g ↦ n (by
    rw [e,Point.isGeneric_iff.mp g,s.generic]; exact Point.isGeneric_generic)
  exact congrArg Pt.toPoint (lift_unique h level s j.right ⟨_,n⟩ ⟨y,ny⟩ ⟨z,nz⟩ rfl e.symm p)

end OAI.NumberTheory.Langlands.FundamentalCurve.Persist
