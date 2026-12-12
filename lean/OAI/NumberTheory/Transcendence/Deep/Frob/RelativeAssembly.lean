module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Conclusion
public import OAI.NumberTheory.Transcendence.Deep.Frob.Relative
public import OAI.NumberTheory.Transcendence.MumfordTate.M.SupplyAssembly

/-! Assemble the relative Frobenius assignment. -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M
open Deep

theorem FullFrobenius.assemblyStep (hr : FrobeniusBridge) (hc : PP.ModelCrystalline) :
    FullFrobenius :=
  fun pp _ => hr pp inferInstance (hc pp inferInstance)

end OAI.NumberTheory.Transcendence.MumfordTate.M
