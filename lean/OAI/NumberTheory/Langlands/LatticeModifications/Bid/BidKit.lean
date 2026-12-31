module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Balanced.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Loan
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CostGap

/-!
# Evaluating costs on balanced lamps
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bid

open Filter Supply PIT Bursary
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M}
variable {s : Station I} {m : I → Marker}

lemma small_iff (hb : ∀ᶠ i in s.U.f, (p i).Balanced) (X : ∀ i, (p i).C) :
    PIT.Small s p m X ↔ Tendsto (fun i => len (p i).C (X i) / s.unit m i) s.U.f (𝓝 0) := by
  apply tendsto_congr'
  filter_upwards [hb] with i h
  rw [h.value]

lemma ble_iff (hb : ∀ᶠ i in s.U.f, (p i).Balanced)
    {X : ∀ i, (p i).C} (U V : ∀ i, Sb (X i)) :
    Ble s p m U V ↔ Tendsto (fun i => gap (U i) (V i) / s.unit m i) s.U.f (𝓝 0) := by
  rw [Ble, small_iff hb]
  simp_rw [Sb.gap_eq_rk, Length.rk_incl_seq]
  rfl

lemma evenBle_iff (hb : ∀ᶠ i in s.U.f, (p i).Balanced)
    {X : ∀ i, (p i).C} (U V : ∀ i, Sb (X i)) :
    EvenBle s p m U V ↔ Tendsto (fun i => rdist (U i) (V i) / s.unit m i) s.U.f (𝓝 0) := by
  rw [EvenBle, ble_iff hb, ble_iff hb]
  constructor
  · rintro ⟨h, k⟩
    simpa only [add_zero, rdist, add_div] using h.add k
  · intro h
    constructor
    · exact squeeze_zero (fun i => div_nonneg (gap_nonneg ..) (s.unit_pos ..).le)
        (fun i => div_le_div_of_nonneg_right (gap_le_rdist ..) (s.unit_pos ..).le) h
    · simp_rw [rdist_comm (U _) (V _)] at h
      exact squeeze_zero (fun i => div_nonneg (gap_nonneg ..) (s.unit_pos ..).le)
        (fun i => div_le_div_of_nonneg_right (gap_le_rdist ..) (s.unit_pos ..).le) h

end OAI.NumberTheory.Langlands.LatticeModifications.Bid
