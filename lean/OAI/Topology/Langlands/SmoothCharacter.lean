module

public import OAI.Topology.Langlands.CompactOpen
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Analysis.Complex.Basic

/-!
# Smooth characters

Continuous characters in complex units are smooth on totally disconnected
locally compact groups.
-/

public section

open Filter Set Topology

namespace OAI.Topology.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

theorem eventually_eq_one_char (χ : G →ₜ* ℂˣ) : ∀ᶠ g in 𝓝 1, χ g = 1 := by
  have h : Continuous fun x => ‖(χ x : ℂ) - 1‖ :=
    ((Units.continuous_val.comp χ.continuous).sub continuous_const).norm
  obtain ⟨K,hK,hsub⟩ := exists_isCO_le (s := {x | ‖(χ x : ℂ) - 1‖ < 1})
    ((isOpen_lt h continuous_const).mem_nhds (by simp))
  obtain ⟨x,hx,hmax⟩ := hK.isCompact.exists_isMaxOn ⟨1,K.one_mem⟩ h.continuousOn
  have hsq : ‖(χ x : ℂ) - 1‖ * ‖(χ x : ℂ) + 1‖ ≤ ‖(χ x : ℂ) - 1‖ := by
    rw [← norm_mul, show ((χ x : ℂ) - 1) * _ = (χ (x*x) : ℂ) - 1 by
      rw [map_mul, Units.val_mul]; ring]
    exact hmax (K.mul_mem hx hx)
  have hz : ‖(χ x : ℂ) - 1‖ ≤ 0 := by
    by_contra! hn
    have hx' : ‖(χ x : ℂ) - 1‖ < 1 := hsub hx
    have htri := norm_sub_le ((χ x : ℂ) + 1) ((χ x : ℂ) - 1)
    rw [show ((χ x : ℂ) + 1) - _ = 2 by ring] at htri
    norm_num at htri
    exact (not_lt_of_ge hsq) (lt_mul_of_one_lt_right hn (by linarith))
  filter_upwards [hK.mem_nhds] with y hy
  exact Units.ext (sub_eq_zero.mp (norm_le_zero_iff.mp ((hmax hy).trans hz)))

end OAI.Topology.Langlands
