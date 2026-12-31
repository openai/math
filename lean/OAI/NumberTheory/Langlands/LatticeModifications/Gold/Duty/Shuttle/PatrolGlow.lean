module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty.Patrol
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty.Tiles

import Mathlib.Topology.Metrizable.Urysohn

/-! # Gold wickets from patrols -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set OAI.NumberTheory.Langlands.Plaque
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty

open Topology.Langlands

variable {J L H : Type} [Group J] [MulAction Jᵐᵒᵖ L] [Group H]
  [MeasurableSpace J] [MeasurableSpace L] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace L] [TopologicalSpace H]
  {G : Geo J L H} {K : Subgroup J}

variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space L] [LocallyCompactSpace L] [SecondCountableTopology L] [BorelSpace L]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]

variable {S X Y Λ : Type*} [Lattice Λ] [Ranked Λ]
  {D : Duty S (Jordan G.ν) Λ} {x : S → X} {y : S → Y}
  {E : X → ℝ} {addr : X → L} {F : Y → ℝ} {addr' : Y → L}
  {u w : Set L} {θ d v : ℝ} {Ω : Jordan G.ν} {μ : Jordan G.ν → ℝ}

variable (ok : G.OK) (k : IsCO K) (sh : D.Shuttle x y E F addr addr' θ (reach G K))
  (left : D.Tiled x E addr d (mat G K) u) (see : Sees G K (closure u) Ω)
  (ms : ∃ C : ℝ, ∀ c ≤ Ω, μ c ≤ C * G.ν.real c)

include ok k sh left see ms

lemma Shuttle.wicket (right : D.Tiled y F addr' v (mat G K) w) (cov : Covers G K Ω u w) :
    D.Wicket x y Ω μ (wall E addr u) (wall F addr' w) θ d v where
  toWeir := sh.weir cov
  trim c hc ε he := by
    let := ok.isHaarMeasure
    obtain ⟨C,hC⟩ := ms
    obtain ⟨p,q,hp,hq,hpq⟩ :=
      exists_margins Ω c (ε := ε / (|C|+1)) (by positivity)
    refine ⟨p,hp.le,q,hq.le,(hC _ sdiff_le).trans ?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith : |C| ≤ |C|+1))
        measureReal_nonneg).trans ((le_div_iff₀' (by positivity)).mp hpq)
    · obtain ⟨pat⟩ := patrol ok k left.1.1.compact see hc hp hq
      let := pat.fin
      exact sh.comb left right (fun _ _ ↦ mat_diff) pat.l pat.r pat.left pat.right pat.cover
        (fun i a _ ↦ pat.guard i a) (fun i a _ ↦ pat.fence i a)

end OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty
