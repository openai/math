module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regime
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-! # Numeric limits at slots -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Topology
variable {I : Type*} {U : UFrame I} {A : Badges}

lemma Flight.top_speed {x m} (hf : Flight U A x m)
    {b} (h : FastestChip U A x (Function.swap m) b) :
    ∀ᶠ i in U.f, ∀ a ∈ A, a ≠ b → (x a).speed (m i a) < (x b).speed (m i b) :=
  (eventually_all_finset _).mpr fun a ha => eventually_all.mpr fun n =>
    (h.2 a ha n).eventually_speed_lt (hf.big _ h.1) (hf.big a ha)

namespace Schedule
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {u : I → Schedule c} {z : Schedule c}

lemma Limit.sigma (h : Limit U A u z) :
    Tendsto (fun i => (u i).sigma A) U.f (𝓝 (z.sigma A)) := by
  refine Tendsto.div (Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_finsetSum _ h.score).neg)
    (tendsto_finsetProd _ fun a ha => ?_) (z.vol_pos A).ne'
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  exact c.continuous_vol.continuousAt.tendsto.comp (h.reference b hb)

end Schedule
end OAI.NumberTheory.Langlands.LatticeModifications
