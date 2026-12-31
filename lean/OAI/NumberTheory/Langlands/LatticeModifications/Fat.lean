module

public import OAI.NumberTheory.Langlands.LatticeModifications.RipeAPI

/-!
# Ripe messages at larger period radius
-/

@[expose] public section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Compression

/-- Uniform peel up to positive fraction of bandwidth. -/
class FatAPI : Prop where
  ripe_msg {Leg : Type} {c : ClockData Leg} (h : Chassis c) (t : Tuner) :
    ∃ b : ℝ, 0 < b ∧
      ∀ᶠ m in comap Micro.M atTop, ∀ l r,
        RipeAt m (b * m.bandwidth) (h.msg t m l r)

lemma BigMicro.fat_msg [FatAPI] {I : Type*} {U : UFrame I} {m : I → Micro}
    (hm : BigMicro U m)
    {Leg : Type} {c : ClockData Leg} (h : Chassis c) (t : Tuner) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in U.f, ∀ l r,
      RipeAt (m i) (b * (m i).bandwidth) (h.msg t (m i) l r) := by
  obtain ⟨b, h0, hp⟩ := FatAPI.ripe_msg h t
  have : Tendsto m U.f (comap Micro.M atTop) := tendsto_comap_iff.mpr hm
  exact ⟨b, h0, this.eventually hp⟩

end OAI.NumberTheory.Langlands.LatticeModifications
