module

public import OAI.NumberTheory.Langlands.WeilDegree.Degree
public import Mathlib.Basic.Real.Basic

/-!
# Upper filtration on a Weil-type group
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
open WeilDegree

/-- An upper ramification filtration. Used in conductor calculations for local
Weil groups and the extended local groups of Paper 2. -/
class UpperRam (W : Type*) [Group W] [TopologicalSpace W] [WeilDegree W] where
  /-- Upper ramification groups (extended by inertia for negative indices). -/
  ram : ℝ → Subgroup W
  normal (r) : (ram r).Normal
  closed (r) : IsClosed (ram r : Set W)
  antitone : Antitone ram
  ram_of_nonpos (r) : r ≤ 0 → ram r = inertia W
  iInf_eq_bot : ⨅ r, ram r = ⊥

attribute [instance] UpperRam.normal

namespace UpperRam

variable (W : Type*) [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W]


@[simp] theorem ram_zero : ram 0 = inertia W := ram_of_nonpos _ le_rfl

theorem ram_le (r : ℝ) : ram r ≤ inertia W := by
  rcases le_total r 0 with h|h
  · exact (ram_of_nonpos r h).le
  · rw [← ram_zero]
    exact antitone h

theorem compact_ram (r : ℝ) : IsCompact (ram (W := W) r : Set W) := by
  have h : IsCompact (inertia W : Set W) := compact_ker
  exact h.of_isClosed_subset (closed r) (ram_le W r)

open Filter Topology

theorem eventually_ram_subset {s : Set W} (hs : s ∈ 𝓝 1) :
    ∀ᶠ r in atTop, (ram (W := W) r : Set W) ⊆ s := by
  obtain ⟨t, hts, ho, ht⟩ := mem_nhds_iff.mp hs
  have h : IsCompact ((inertia W : Set W) \ t) :=
    (show IsCompact (inertia W : Set W) from compact_ker).diff ho
  have hd : Disjoint ((inertia W : Set W) \ t) (⋂ r, (ram (W := W) r : Set W)) := by
    apply Set.disjoint_left.mpr
    rintro g ⟨-, hn⟩ hg
    have hg1 : g ∈ (⊥ : Subgroup W) := by
      rw [← iInf_eq_bot, Subgroup.mem_iInf]
      exact Set.mem_iInter.mp hg
    rw [Subgroup.mem_bot] at hg1
    exact hn (hg1.symm ▸ ht)

  obtain ⟨r, hr⟩ := h.elim_directed_family_closed (fun r => ram (W := W) r) closed hd
    (fun i j => ⟨max i j, antitone (le_max_left i j), antitone (le_max_right i j)⟩)
  filter_upwards [eventually_ge_atTop r] with r' hrr'
  intro g hg
  apply hts
  by_contra hn
  exact Set.disjoint_left.mp hr ⟨ram_le W r' hg, hn⟩ (antitone hrr' hg)

end UpperRam
end OAI.NumberTheory.Langlands
