module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Collision

public section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

universe u

/-- Thermal packing rigorously, as used by the edge argument. -/
theorem packing : Packing.{u} where
  collision D h := (D.frame h).some.collision

end OAI.NumberTheory.ShaFiniteness.Thermal
