module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.MarkedLines
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Basic

/-!
# Arc estimates on centered lines

*Arithmetic estimates* H, §10. Geometric tail bound (cf. Curves.Taylor.RationalGrowth
for related polynomial estimates/patterns). Points in a compact pen at
fixed arc argument, with clearance proportional to its norm.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Set Filter Metric _root_.Topology

def pen (cusp : Prop) (C : ℝ) (w : ℂ) : Set ℂ :=
  {z | ‖z‖ ≤ 2 * C * ‖w‖ ∧ (cusp → ‖z - w‖ ≤ ‖w‖ / 2)}

theorem compact_pen (cusp : Prop) (C : ℝ) (w : ℂ) : IsCompact (pen cusp C w) := by
  refine (isCompact_closedBall 0 (2 * C * ‖w‖)).of_isClosed_subset ?_
    (fun z hz => by simpa using hz.1)
  refine (isClosed_le continuous_norm continuous_const).inter ?_
  by_cases h : cusp
  · simp only [h, true_implies]
    exact isClosed_le (continuous_id'.sub continuous_const).norm continuous_const
  · simp [h]
    exact isClosed_univ

-- often_pen in StageProof.

/-- Around zero the only possible puncture is at zero, and only if cusp. -/
def MarkedLines.Centered {T : Type} [TopologicalSpace T] (P : MarkedLines T)
    (S : Set T) (cusp : Prop) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ t ∈ S, ∀ z : ℂ, ‖z‖ < d → (cusp → z ≠ 0) → z ∈ P.U t

theorem MarkedLines.Centered.pen_room {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {S : Set T} {cusp : Prop} (h : P.Centered S cusp) (C : ℝ) :
    ∀ᶠ w in 𝓝 (0:ℂ), ∀ t ∈ S, ∀ z ∈ pen cusp C w,
      ball z (‖w‖/2) ⊆ (P.U t : Set ℂ) := by
  obtain ⟨d,hd,h⟩ := h
  have he : Continuous (fun w : ℂ => ‖w‖/2 + 2 * C * ‖w‖) := by fun_prop
  filter_upwards [he.continuousAt.eventually (ge_mem_nhds (a := d) (by simpa using hd))]
    with w hw
  intro t ht z hz x hx
  apply h t ht
  · refine (norm_le_insert' x z).trans_lt ?_
    rw [add_comm, ← dist_eq_norm]
    exact ((add_lt_add_of_lt_of_le hx hz.1).trans_le hw)
  · rintro hc rfl
    rw [mem_ball, dist_zero_left] at hx
    linarith [hz.2 hc, norm_sub_norm_le w z, norm_sub_rev w z]

theorem MarkedLines.centered_of {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {S : Set T} (hs : IsCompact S) {cusp : Prop} {D : Type} [Finite D]
    (h : D → T → ℂ) (hc : ∀ i, Continuous (h i))
    (hz : ∀ i, (cusp ∧ ∀ t ∈ S, h i t = 0) ∨ ∀ t ∈ S, h i t ≠ 0)
    (hm : ∀ t z, z ∈ P.U t ↔ ∀ i, z ≠ h i t) :
    P.Centered S cusp := by
  have he (i) : ∀ᶠ d in 𝓝 (0 : ℝ),
      ∀ t ∈ S, ∀ z : ℂ, ‖z‖ < d → (cusp → z ≠ 0) → z ≠ h i t := by
    rcases hz i with ⟨hh,h0⟩ | hp
    · exact .of_forall fun _ t ht _ _ hz => (h0 t ht).symm ▸ hz hh
    · obtain ⟨c,hc,hb⟩ := hs.exists_forall_le' (hc i).norm.continuousOn
        (fun t ht => norm_pos_iff.mpr (hp t ht))
      filter_upwards [ge_mem_nhds hc] with d hd t ht z hz _
      rintro rfl
      exact ((hz.trans_le hd).not_ge (hb _ ht))
  obtain ⟨d,hd,h⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_all.mpr he).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  exact ⟨d,hd,fun t ht z hz h0 => (hm t z).mpr fun i => h i t ht z hz h0⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
