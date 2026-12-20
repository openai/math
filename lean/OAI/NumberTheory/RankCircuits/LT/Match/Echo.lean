module
public import OAI.NumberTheory.RankCircuits.LT.Base.Dispatch

/-! A rational root-ratio cannot escape at one place in isolation. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open Filter Topology

variable {E : Type} [Field E] [NumberField E]

/-- Discrete rational points; supplied by Base. -/
def EchoFloor (E : Type) [Field E] [NumberField E] : Prop :=
  ∀ C : Set (Ade E), IsCompact C → (Ade.diag ⁻¹' C).Finite

private lemma small_int (v : Place E) {x : v.F} (h : ‖x‖ ≤ 1) : x ∈ v.int := by
  rcases v with ⟨_|r,v⟩
  · change x ∈ v.int
    rw [Spot.int_none]
    trivial
  · exact Spot.mem_int.mpr h

private lemma patch (v : Place E) {x : E} {y : Ade E}
    (hx : 1 < ‖v.read (Ade.diag x)‖)
    (e : v.read (Ade.diag (x+x⁻¹)) = v.read y) :
    ∃ z : v.F, ‖z‖ ≤ 1 ∧ v.read (Ade.diag x) = v.read y - z := by
  simp only [Place.read_diag] at hx e ⊢
  rw [map_add, map_inv₀] at e
  refine ⟨_ , ?_, eq_sub_of_add_eq e⟩
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ hx.le

private def small (w : Place E) (C : Set (Ade E)) : Set E :=
  {x | ‖w.read (Ade.diag x)‖ ≤ 1 ∧
    ∃ y ∈ C, ∀ v : Place E, v ≠ w → v.read (Ade.diag (x+x⁻¹)) = v.read y}

private lemma tiny (w : Place E) {C : Set (Ade E)} (hc : IsCompact C)
    (h : EchoFloor E) : (small w C).Finite := by
  have hs (x : E) (hx : x ∈ small w C) (v : Place E)
      (hv : 1 < ‖v.read (Ade.diag x)‖) :
      ∃ y ∈ C, ∃ z : v.F, ‖z‖ ≤ 1 ∧ v.read (Ade.diag x) = v.read y - z := by
    obtain ⟨hw,y,hy,e⟩ := hx
    exact ⟨y,hy,patch v hv (e v (by rintro rfl; exact hv.not_ge hw))⟩
  suffices hp : IsCompact (closure (Ade.diag '' small w C)) from
    (h _ hp).subset fun x hx => subset_closure (Set.mem_image_of_mem _ hx)
  refine Ade.precompact_place ?_ ?_
  · intro v
    obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn v.continuous_read.continuousOn
    apply (isCompact_closedBall 0 (max 1 (B+1))).closure_of_subset
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases le_or_gt ‖v.read (Ade.diag x)‖ 1 with hl|hl
    · exact le_max_of_le_left hl
    obtain ⟨y,hy,z,hz,e⟩ := hs x hx v hl
    rw [e]
    exact le_max_of_le_right ((norm_sub_le _ _).trans (add_le_add (hB _ hy) hz))
  · filter_upwards [Ade.compact_late_place hc] with v hv
    rintro _ ⟨x,hx,rfl⟩
    rcases le_or_gt ‖v.read (Ade.diag x)‖ 1 with hl|hl
    · exact small_int v hl
    obtain ⟨y,hy,z,hz,e⟩ := hs x hx v hl
    rw [e]
    exact sub_mem (hv _ hy) (small_int v hz)

lemma echo (h : EchoFloor E) (w : Place E) {C : Set (Ade E)} (hc : IsCompact C) :
    ∃ B, ∀ r y : Ade E, y ∈ C → (∀ v : Place E, v ≠ w → v.read r = v.read y) →
      B < ‖w.read r‖ → ∀ x : E, r ≠ Ade.diag (x+x⁻¹+2) := by
  obtain ⟨B,hB⟩ := ((tiny w (hc.image (show Continuous (fun x : Ade E => x - 2) by fun_prop)) h).image
    (fun x => ‖w.read (Ade.diag (x+x⁻¹+2))‖)).bddAbove
  refine ⟨B, ?_⟩
  intro r y hy e hlt
  have key (x : E) (hx : ‖w.read (Ade.diag x)‖ ≤ 1) :
      r ≠ Ade.diag (x+x⁻¹+2) := by
    rintro rfl
    refine hlt.not_ge (hB ⟨x,⟨hx,y-2,⟨y,hy,rfl⟩,fun v hv => ?_⟩,rfl⟩)
    rw [map_sub, ← e v hv, map_add Ade.diag _ 2, map_ofNat Ade.diag,
        map_add v.read _ 2, add_sub_cancel_right]
  intro x
  rcases le_or_gt ‖w.read (Ade.diag x)‖ 1 with hx|hx
  · exact key x hx
  rw [show x+x⁻¹=x⁻¹+x⁻¹⁻¹ by rw [inv_inv, add_comm]]
  apply key
  rw [w.read_diag] at hx ⊢
  rw [map_inv₀, norm_inv]
  exact inv_le_one_of_one_le₀ hx.le

end OAI.NumberTheory.RankCircuits.LT.Match
