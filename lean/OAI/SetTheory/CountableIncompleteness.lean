module

public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Countable incompleteness of ultrafilters
-/

public section

namespace OAI.SetTheory

open Filter Set

/-- An ultrafilter fails to be closed under countable intersections precisely when
some natural-valued function tends to infinity along it. -/
theorem not_countableInterFilter_iff_exists_tendsto_atTop {ι : Type*} (u : Ultrafilter ι) :
    ¬ CountableInterFilter u.toFilter ↔ ∃ f : ι → ℕ, Tendsto f u atTop := by
  classical
  constructor
  · intro hu
    by_contra hn
    apply hu
    constructor
    intro S hS hmem
    by_contra h
    let := hS.toEncodable
    -- Off the intersection, record the index of any set missing the point.
    have hmiss (x : ι) (hx : x ∉ ⋂₀ S) : ∃ s : S, x ∉ s.val := by
      by_contra! hall
      exact hx (mem_sInter.mpr fun s hs => hall ⟨s, hs⟩)
    let f (x : ι) := if hx : x ∉ ⋂₀ S then Encodable.encode (hmiss x hx).choose else 0
    apply hn
    refine ⟨f, tendsto_atTop.mpr fun n => ?_⟩
    have hfin : {s : S | Encodable.encode s < n}.Finite :=
      (finite_lt_nat n).preimage Encodable.encode_injective.injOn
    have he : ∀ᶠ x in u, ∀ s : S, Encodable.encode s < n → x ∈ s.val :=
      (eventually_all_finite hfin).mpr fun s _ => hmem s.val s.property
    have hout : ∀ᶠ x in u, x ∉ ⋂₀ S := Ultrafilter.eventually_not.mpr h
    filter_upwards [he, hout] with x he hx
    simp only [f, dite_eq_left hx]
    exact le_of_not_gt fun hlt => (hmiss x hx).choose_spec (he _ hlt)
  · rintro ⟨f, hf⟩ h
    let := h
    have he : ∀ᶠ x in u, ∀ n : ℕ, n ≤ f x :=
      eventually_countable_forall.mpr (tendsto_atTop.mp hf)
    obtain ⟨x, hx⟩ := he.exists
    exact Nat.not_succ_le_self _ (hx (f x + 1))

end OAI.SetTheory
