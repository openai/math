module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.RealGeometry
public import OAI.NumberTheory.Transcendence.Deep.Frob.Conclusion
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Supply
public import OAI.NumberTheory.Transcendence.MumfordTate.A.ModelKit

/-! Assembly: geometric and measurement inputs for actual systems. -/

public section
namespace OAI.NumberTheory.Transcendence.MumfordTate

open Deep G

theorem G.ModelReady.assemblyStep (hg : RealGeometryTheorem) (hc : PP.ModelCrystalline)
    (hb : M.MeasuredB) (hf : M.MeasuredF) :
    ModelReady where
  ready pp h := by
    have := hg pp (hc pp h)
    exact ⟨{
      toRealGeo := pp.realGeo
      measuredB := hb pp
      measuredF := hf pp pp.realGeo.crTate
    }⟩

theorem ComparingModels.assemblyStep [ModelReady] [ReadyComparison] :
    ComparingModels where
  geo pp _ := by
    have := ModelReady.ready pp
    exact pp.ready_realGeometry
  comparing pp _ := by
    have := ModelReady.ready pp
    exact ReadyComparison.comparing pp

end OAI.NumberTheory.Transcendence.MumfordTate
