module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shape
public import OAI.NumberTheory.Langlands.RankedBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Side.Compare
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Rank and occupancy
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Socket

open _root_.MeasureTheory

variable {K : Sky}

/-- Occupancy laws yielding rank normalized to total one if mass is positive. -/
structure Meter (X : Shape K) (L : Type*) [Lattice L] where
  occ : L → Profile K.G
  mono {x y} (h : x ≤ y) : occ x ≤ᵐ[K.κ] occ y
  le (x) : occ x ≤ᵐ[K.κ] X.thick
  mod (x y) : (occ (x ⊓ y) + occ (x ⊔ y) : Profile K.G) =ᵐ[K.κ] (occ x + occ y : Profile K.G)
  sep {x y} (h : x ≤ y) : occ x =ᵐ[K.κ] occ y → x = y

namespace Meter

variable {X : Shape K} {L : Type*} [Lattice L] (m : Meter X L)

/-- Rank from occupancy. -/
def rate (x : L) : ℝ := X.side.mass (m.occ x) / X.mass

theorem mass_mul_rate (x : L) :
    X.mass * m.rate x = X.side.mass (m.occ x) := by
  rcases X.mass_nonneg.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact le_antisymm (Side.mass_nonneg ..) ((X.side.mass_mono (m.le x)).trans h.ge)
  · exact mul_div_cancel₀ _ h.ne'

theorem mass_mod (s : Side) (x y : L) :
    s.mass (m.occ (x ⊔ y)) + s.mass (m.occ (x ⊓ y)) = s.mass (m.occ x) + s.mass (m.occ y) := by
  simpa [add_comm] using s.mass_congr (m.mod x y)

/-- The induced rank structure. -/
@[instance_reducible] def ranked : Ranked L where
  rk := m.rate
  rk_strictMono := by
    intro x y h
    by_contra! he
    have hle := mul_le_mul_of_nonneg_left he X.mass_nonneg
    rw [mass_mul_rate, mass_mul_rate] at hle
    have hv : X.side.mass (m.occ y - m.occ x) = 0 := by
      rw [X.side.mass_sub_of_ae (m.mono h.le),
        le_antisymm hle (X.side.mass_mono (m.mono h.le)), sub_self]
    apply h.ne
    apply m.sep h.le
    filter_upwards [(X.side.mass_eq_zero_iff _).mp hv, m.mono h.le] with z hz hle
    rw [Profile.sub_apply, max_eq_left (sub_nonneg.mpr hle)] at hz
    exact (sub_eq_zero.mp hz).symm
  rk_sup_add_rk_inf x y := by
    unfold rate
    rw [← add_div, ← add_div, mass_mod]

theorem upper (s : Side) :
    ∃ C, 0 ≤ C ∧ ∀ x y : L, x ≤ y →
      s.mass (m.occ y) - s.mass (m.occ x) ≤ C * (m.rate y - m.rate x) := by
  obtain ⟨c, hc, hc'⟩ := s.mass_comp_sub X.side X.thick
  refine ⟨_, mul_nonneg hc X.mass_nonneg, fun x y e ↦ ?_⟩
  rw [mul_assoc, mul_sub, mass_mul_rate, mass_mul_rate]
  exact hc' _ _ (m.mono e) (m.le y)

theorem lower (s : Side) :
    ∃ C, 0 ≤ C ∧ ∀ x y : L, x ≤ y →
      m.rate y - m.rate x ≤ C * (s.mass (m.occ y) - s.mass (m.occ x)) := by
  obtain ⟨c, hc, hc'⟩ := X.side.mass_comp_sub s X.thick
  refine ⟨_, div_nonneg hc X.mass_nonneg, fun x y e ↦ ?_⟩
  rw [rate, rate, ← sub_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hc' _ _ (m.mono e) (m.le y)) X.mass_nonneg

theorem continuous_mass (s : Side) :
    letI := m.ranked
    letI := Ranked.metricSpace L
    Continuous (fun x ↦ s.mass (m.occ x)) := by
  let := m.ranked
  let := Ranked.metricSpace L
  obtain ⟨c, hc, hc'⟩ := m.upper s
  apply LipschitzWith.continuous (K := ⟨c, hc⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, dist_eq_rdist, rdist_eq]
  apply le_trans _ (hc' _ _ (inf_le_left.trans le_sup_left))
  rw [abs_sub_le_iff]
  exact ⟨sub_le_sub (s.mass_mono (m.mono le_sup_left)) (s.mass_mono (m.mono inf_le_right)),
    sub_le_sub (s.mass_mono (m.mono le_sup_right)) (s.mass_mono (m.mono inf_le_left))⟩

end Meter
end Socket
end OAI.NumberTheory.Langlands.GaloisReciprocity
