module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PodiumExtract
import OAI.NumberTheory.Langlands.Euler.Limit

/-! Interpolation from a rational grid. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak

open Podium Filter Topology

public lemma podium_interpolate : Interpolation := by
  intro I l _ P D deg ζ sample
  let vals (j : Bool) (n : ℕ) : ℂ := if j then n - ζ else n + 1
  have det := Euler.determining_pi (U := fun j => Set.range (vals j))
    (fun j => Set.infinite_range_of_injective (by
      intro m n h
      cases j <;> simpa [vals] using h))
  have d : ∀ᶠ i in l, (P i).totalDegree ≤ D := .of_forall deg
  obtain ⟨p,t⟩ := det.has_limit d (by
    intro x hx
    obtain ⟨m,em⟩ := hx false trivial
    obtain ⟨n,en⟩ := hx true trivial
    have e : x = fun j : Bool => if j then ↑(n:ℚ) - ζ else ↑((m:ℚ)+1) := by
      push_cast
      funext j
      cases j
      · exact em.symm
      · exact en.symm
    rw [e]
    exact sample (m+1) n (by positivity))
  exact ⟨p,Euler.totalDegree_limit d t,fun _ _ =>
    Euler.tendsto_eval d t tendsto_const_nhds⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
