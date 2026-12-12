module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Policy

/-!
# Tray mask: bounded log-dimension cost

Here bounded along the ultrafilter. Useful in particular when
controlling dimensions even of auxiliary registers.

As in MetricCompletion.Policy, using the HasRate API there.
Small file for interface stability.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter
open OAI.NumberTheory.Transcendence.Schanuel Circuit

namespace Mask

variable {ι : Type} (m : ValuedScale ι)

def rated : Mask (Safe m) where
  ok A := ∃ c, A.HasRate c
  unit := ⟨_, Safe.hasRate_unit⟩
  pair := by
    rintro _ _ ⟨a,h⟩ ⟨b,g⟩
    exact ⟨_, h.pair g⟩

-- As in Supply.radix_iff, with no alphabet restriction.
theorem rated_iff (A : Safe m) :
    (rated m).ok A ↔
    ∃ c, ∀ᶠ i in m.U, m.step i ^ 2 * Real.log (A.dim i) ≤ c := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c+1,h.eventually (ge_mem_nhds (lt_add_one _))⟩
  · rintro ⟨c,h⟩
    exact ⟨_,Safe.hasRate_of_bound _ h⟩

theorem poly_le_rated : poly m ≤ rated m := by
  intro A h
  have n i : 0 ≤ Real.log (A.dim i) := Real.log_nonneg (A.one_le_dim' i)
  have mild : m.Mild (fun i => Real.log (A.dim i)) :=
    ChargeScale.Polyn.mild_log h (.of_forall fun _ => Fintype.card_pos)
  refine (rated_iff m A).mpr ⟨1,?_⟩
  filter_upwards [mild 2 (by norm_num) 1 one_pos] with i h
  rw [Real.rpow_two] at h
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (m.step_pos i).le (m.step_le i) _) (n i)) h

theorem radix_le_rated [Digit] : radix m ≤ rated m :=
  fun _ h => h.2

theorem neat_le_rated [Digit] : neat m ≤ rated m :=
  le_trans (neat_le_radix m) (radix_le_rated m)

theorem library_le_rated [Digit] : library m ≤ rated m := by
  intro A h
  change Library A at h
  induction h with
  | pol g => exact poly_le_rated _ g
  | bin g => exact @radix_le_rated _ m baseTwo _ g
  | radix g => exact radix_le_rated _ g
  | pair _ _ ih jh => exact (rated m).pair ih jh

end Mask

abbrev ThermalInput.rated (F : ThermalInput) [Digit] : F.Policy where
  Bin := Mask.rated _
  poly := Mask.poly_le_rated _
  neat := Mask.neat_le_rated _
  two := @Mask.neat_le_rated _ _ Mask.baseTwo

end OAI.NumberTheory.Transcendence.PeriodBounds
