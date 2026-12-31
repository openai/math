module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tune
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointLieRange
public import OAI.NumberTheory.Langlands.LevelRegular
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular

/-! All structure results, assembly. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Filter Topology WireSys SubRightAct Refrain

class SpectrumSpan : Prop extends LieRange, LevelRegularFixAPI, ResolutionAPI false,
    RegularResolutionAPI where
  lift : BasedLiftAPI false
  unique : BasedUniqueAPI
  testKit : BasedTestAPI

attribute [local instance] SpectrumSpan.lift SpectrumSpan.unique SpectrumSpan.testKit

variable [SpectrumSpan] [HaveLieSpectrum]

attribute [local instance] Forecast.totalKit

section

variable {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion B.P G}
    (level : m.IsLevel)
include level

theorem complete_fixed [Finite G] (J : Subgroup G) :
    CompleteFixed m J (fixed J m.D) := by
  have src := HaveLieSpectrum.structureLie level
  obtain ⟨_,_,full,ph⟩ := level.exists_witness
  have h := lie_weather full ph
  have r : (fixed J m.D).sub.Regular := by
    rw [fiber_fixed]
    exact LevelRegularFixAPI.regular_fix _ h.opt.D_regular h.opt.D_scales _
  have d := h.fixedBearing J r src
  have k {t : Tape B.P (1/50)} {l : t.Label G} (f : t.Full) (p : l.Phase m)
      {a ε} (ha : ColorStep J a ε) :
      ∀ᶠ w in atTop, ∃ n : (t.T w).Neutral, (fixed J m.D).sub.mem (X := n.inN) (l.kernel w a) :=
    (eventually_ge_atTop 0).mono fun _ hw ↦
      let h := lie_weather f p
      ⟨h.hasTape hw, h.fixedKernel J ha.inv hw _⟩
  exact {
    sys := fiber_fixed J m.D
    action z _ _ hp := (time_eval J m.D hp z).symm
    structureD := d.cod h
    surj := surjective_res d.le d.sep
    fibers := h.fixedFibers J r src
    time x z := h.bright.res_act d.bright d.le (inject z) z (fun _ _ hp ↦ time_eval J m.D hp z) x
    restricted f p _ := (lie_weather f p).fixedSame J r src
    kernel f p _ _ ha := k f p ha.color
    determination f p x y e :=
      (lie_weather f p).fixedDetermination J r src x y fun ε pos ↦ by
        obtain ⟨_,m,c,g⟩ := e ε pos
        exact ⟨_,m,c.color,g⟩
    illustrated _ := WireClass.illustrated r (scales J _ h.opt.D_scales)
      (Refrain.continuous J _ h.opt.D_continuous)
    kernel' f p := k f p
    determination' f p := (lie_weather f p).fixedDetermination J r src
  }

theorem complete_lie : CompleteLie m where
  illustrated _ := by
    obtain ⟨_,_,full,ph⟩ := level.exists_witness
    have h := lie_weather full ph
    exact WireClass.illustrated h.opt.D_regular h.opt.D_scales h.opt.D_continuous
  tests full ph := by
    have h := lie_weather full ph
    exact ⟨LampTest.craft h.separation h.tape.pos, fun _ _ test ↦
      (eventually_ge_atTop 0).mono fun _ hw ↦
        test.regular.kernel_rat h.label h.tape hw⟩
  fixed J := ⟨_,complete_fixed level J⟩
  determination full ph x y e := by
    have h := lie_weather full ph
    have src := HaveLieSpectrum.structureLie level
    obtain ⟨z,rfl,u,rfl,eq⟩ := h.whisper src.toSeparated (x := x) (y := y)
      (K := {1}) isCompact_singleton (fun U o k => by
        obtain ⟨a,p,s,g⟩ := e U (o.mem_nhds (k rfl))
        exact ⟨a,p,s,h.knell_of_wsp src x y a g⟩)
    rw [actPoint_one,actPoint_one] at eq
    exact Pt.injective eq

end

theorem lieStructure : StructureAPI where
  inclusion s l := WireClass.exists_commutes s l
  lie level _ _ full ph := by
    have src := HaveLieSpectrum.structureLie level
    have h := lie_weather full ph
    exact ⟨fun a ↦ (eventually_ge_atTop 0).mono fun _ hw ↦
      ⟨h.hasTape hw,h.kernel_mem a hw _⟩, h.determination src, fun _ ↦ h.same src⟩
  fixed level J := ⟨_,(complete_fixed level J).toFixedStructure⟩

omit [HaveLieSpectrum] in
theorem pointTheorems [HaveSpectrum] [TowerCompletionAPI] [LevelCoverAPI]
    [TowerRegularAPI] : PointTheorems :=
  letI := lieStructure
  { liePlus := complete_lie
    towerPlus L _ := WireClass.illustrated L.regular L.scales L.continuous
    resolution := inferInstance }

end OAI.NumberTheory.Langlands.FundamentalCurve
