module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Tar
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Wedge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Heading

/-!
# Label geometry for horizontal counter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply Lab PIT

@[instance_reducible]
def head (F : Face) (a : ℚ) : Heading ℚ (Option F) where
  label x b := duo (fun i => x i) b
  cone := (wedge F a).cone
  eff b := 0 ≤ b
  live := Live F a

theorem head_valid {F : Face} {a : ℚ} (hF : F.Nonempty) (ha : 0 < a) :
    (head F a).Valid F where
  finite := inferInstance
  zero := le_rfl (α := ℚ)
  add := add_nonneg
  label_add _ _ _ _ := (duo_add ..).symm
  surj z := by
    let x (c : Col) := if h : c ∈ F then z (some ⟨c,h⟩) else 0
    refine ⟨x, z none, fun c hc => dite_eq_right hc, ?_⟩
    show duo _ _ = _
    funext i
    cases i <;> simp [x]
  live_of_pos {x b} hx hz := by
    have : Nonempty F := ⟨⟨_, hF.choose_spec⟩⟩
    change (wedge F a).cone.Pos (qr (duo (fun i => x i) b)) at hz
    have w (c : Col) (hc : c ∈ F) : 0 < x c := by
      simpa using wedge_width_pos ha hz ⟨c,hc⟩
    have nb : 0 < b := by simpa using wedge_fee_pos ha hz
    refine ⟨⟨hx, ?_, ?_⟩, nb.le, ?_⟩
    · intro c
      by_cases hc : c ∈ F
      · exact (w c hc).le
      · exact (hx c hc).ge
    · intro r hr
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
      exact ⟨_, w c hc⟩
    · unfold cap
      rw [← Finset.sum_attach]
      have : (b : ℝ) < a * ∑ c : F, (x c : ℝ) := by
        simpa using wedge_fee_lt ha hz
      exact_mod_cast this.le
  live_add := Live.add
  bright h := ⟨Live.white h, Live.nonneg h⟩

open Euler

theorem live_axis {F : Face} {a b : ℚ} {r}
    (hb : 0 ≤ b) (ha : b ≤ a) (hr : F.slots ⊆ {r}) (i : F) :
    Live F a (axis i.val) b := by
  refine ⟨⟨?_, ?_, ?_⟩, hb, ?_⟩
  · intro j hj
    have : j ≠ i := fun h => hj (h.symm ▸ i.property)
    simp [axis_eq_single, this]
  · intro j
    by_cases h : j = i <;> simp [axis_eq_single, h]
  · intro r' h
    have hi : i.val.1 ∈ F.slots := Finset.mem_image_of_mem _ i.property
    have e : r' = i.val.1 :=
      (Finset.mem_singleton.mp (hr h)).trans (Finset.mem_singleton.mp (hr hi)).symm
    exact ⟨i.val.2, by simp [e, axis_eq_single]⟩
  · simpa [cap, axis_eq_single, Pi.single_apply] using ha

theorem label_axis (F : Face) (a b : ℚ) (i : F) :
    (head F a).label (axis i.val) b = duo (axis i) b := by
  show duo _ _ = _
  congr 1
  funext j
  simp [axis_eq_single, Pi.single_apply]

end OAI.NumberTheory.Langlands.LatticeModifications.XP
