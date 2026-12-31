module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Loading
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Local choice of a domain

Compact envelope of a point; local palette gauges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clearance

open Filter Topology

variable {Leg : Type} {c : ClockData Leg}

lemma Domain.Strict.mono {D : Domain c} {p q ord} (h : D.Strict q ord)
    (hq : 0 < q) (le : q ≤ p) : D.Strict p ord :=
  fun _ ht => ⟨(h _ ht).1, (h _ ht).2.mono (Real.log_le_log
    (Nat.cast_pos.mpr hq) (Nat.cast_le.mpr le))⟩

variable [Fintype Leg] {I : Type*}

theorem Domain.local_choice [Finite I] {z : I → c.Color} {q : ℕ} {ord}
    (strict : ∀ i, c.Strict ord (z i)) (spread : ∀ i, c.Spread (Real.log q) (z i))
    {σ : ℝ} (pos : 0 < σ) :
    ∃ D : Domain c, D.Good ∧ D.Strict q ord ∧ D.σ = σ ∧ ∀ i, D.K ∈ 𝓝 (z i) := by
  choose K nh sub compact using fun i => local_compact_nhds
    ((strict i).eventually.and (spread i).eventually)
  let D : Domain c := ⟨⋃ i, K i, σ⟩
  have s : D.Strict q ord := by
    intro t ht
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
    exact sub i hi
  exact ⟨D, ⟨pos,isCompact_iUnion compact,fun _ ht => (s _ ht).1.basic⟩,
    s,rfl,fun i => mem_of_superset (nh i) (Set.subset_iUnion K i)⟩

variable [Fintype I]

theorem Load.local_choice {h : I → ℚ} (hh : ∀ i, 0 < h i)
    {z : I → c.Color} (hz : Function.Surjective (c.polar z)) :
    ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ᶠ u in 𝓝 z, Load c σ u h := by
  have e := eventually_load c hh (span_polar_surjective c hz)
  rw [nhds_prod_eq] at e
  exact e.curry

end OAI.NumberTheory.Langlands.LatticeModifications.Clearance
