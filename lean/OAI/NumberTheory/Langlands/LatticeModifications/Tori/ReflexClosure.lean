module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.Reflex
import OAI.NumberTheory.Langlands.LatticeModifications.Tori.Bend
import OAI.NumberTheory.Langlands.NormModulus
import OAI.NumberTheory.Langlands.TraceNormProperties

/-! Closure for reflex norm compatibility. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori

theorem reflexLaws : ReflexLaws := by
  exact {
    map_reflex := fun η x s j => bent η x s j (fun t _ _ u h =>
      Idele.map_norm_of_prod t.toRingHom s.toRingHom u h x)
    time_reflex := fun η x j => bend_time η x j (fun t => Idele.modulus_norm t x) }
