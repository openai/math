module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamLineGeometry
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Space

/-!
# Anchors on a measuring line
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.LineGeometry

open Polynomial

/-- A rational point can serve as anchor for a station on this line. -/
structure Anchors (L : LineGeometry ℚ) (a : ℚ) : Prop where
  shape : ∃ Q : ℤ[X], Q.coeff 0 = 1 ∧ L.d = X * Q.map (algebraMap ℤ ℚ)
  card : 2 ≤ (L.line.poles (algebraMap ℚ ℂ)).card
  pos : 0 < a
  small : 10 * a ≤ 1
  clear : ∀ z ∈ L.line.poles (algebraMap ℚ ℂ), z ≠ 0 → 10 * (a : ℝ) < ‖z‖

/-- The station base. -/
abbrev station (G : LineGeometry ℚ) {a : ℚ} (ha : G.Anchors a) : L.Base where
  line := G.line
  sep := G.aff.sep
  shape := ha.shape
  card := ha.card
  a := a
  pos := ha.pos
  small := ha.small
  clear := ha.clear

lemma Anchors.ordinary {G : LineGeometry ℚ} {a : ℚ} (ha : G.Anchors a) :
    G.d.eval a ≠ 0 := by
  intro hz
  apply (G.station ha).anchor.prop
  apply (G.line.mem_poles (algebraMap ℚ ℂ) _).2
  change G.d.eval₂ (algebraMap ℚ ℂ) (algebraMap ℚ ℂ a) = 0
  rw [eval₂_at_apply, hz, map_zero]

open Filter Topology

theorem eventually_anchors (G : LineGeometry ℚ)
    (shape : ∃ Q : ℤ[X], Q.coeff 0 = 1 ∧ G.d = X * Q.map (algebraMap ℤ ℚ))
    (card : 2 ≤ (G.line.poles (algebraMap ℚ ℂ)).card) :
    ∀ᶠ a in 𝓝[>] 0, G.Anchors a := by
  have little : Tendsto (fun a : ℚ => 10 * (a : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun a : ℚ => 10 * (a : ℝ)) :=
      continuous_const.mul Rat.continuous_coe_real
    simpa using (h.continuousAt (x := 0)).continuousWithinAt
      (s := Set.Ioi 0) |>.tendsto
  have clear : ∀ᶠ a : ℚ in 𝓝[>] 0, ∀ z ∈ G.line.poles (algebraMap ℚ ℂ),
      z ≠ 0 → 10 * (a : ℝ) < ‖z‖ := by
    rw [eventually_all_finset]
    intro z _
    by_cases hz : z = 0
    · exact Eventually.of_forall fun _ h => (h hz).elim
    · exact (little.eventually (gt_mem_nhds (norm_pos_iff.mpr hz))).mono
        fun _ h _ => h
  filter_upwards [clear, self_mem_nhdsWithin, little.eventually (gt_mem_nhds zero_lt_one)]
    with a hclear hpos hsmall
  exact ⟨shape, card, hpos, by exact_mod_cast (le_of_lt hsmall), hclear⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.LineGeometry
