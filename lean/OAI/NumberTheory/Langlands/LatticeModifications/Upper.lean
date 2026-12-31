module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.High
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Carve

/-!
# Upper widths have high sum
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac


open Supply Filter

variable {F G : Face}

lemma Oriel.upper_le_highSum (ne : F.Nonempty) : Oriel.upper F ≤ XP.highSum F := by
  have pos (b : ℚ) : ∀ᶠ x in Oriel.upper F, F.White x ∧ b ≤ ∑ c ∈ F, x c := by
    apply eventually_map.mpr
    filter_upwards [eventually_ge_atTop (fun _ : F => max b 1)] with y h
    have k {i} (hi : i ∈ F) : max b 1 ≤ F.extend y i := by
      rw [Face.extend_apply, dite_eq_left hi]
      exact h _
    have p {i} (hi : i ∈ F) := zero_lt_one.trans_le ((le_max_right ..).trans (k hi))
    obtain ⟨i,hi⟩ := ne
    refine ⟨⟨F.supports_extend y, fun i => ?_, ?_⟩, le_trans ((le_max_left ..).trans (k hi))
      (Finset.single_le_sum (fun j hj => (p hj).le) hi)⟩
    · by_cases u : i ∈ F
      · exact (p u).le
      · exact (F.supports_extend y i u).ge
    · rintro r hr
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
      exact ⟨j.2,p hj⟩
  exact le_inf (map_le_iff_le_comap.mp <| tendsto_atTop.2 fun b =>
    (pos b).mono fun _ => And.right) (le_principal_iff.mpr ((pos 0).mono fun _ => And.left))

namespace XP

lemma highSum_mono (sub : F ⊆ G) (slots : F.slots = G.slots) :
    highSum F ≤ highSum G := by
  refine le_inf (map_le_iff_le_comap.mp <| (highSum_tendsto F).congr' ?_)
    (le_principal_iff.mpr ?_)
  · filter_upwards [highSum_white F] with x h using
      Finset.sum_subset sub fun i _ hi => h.supports i hi
  · filter_upwards [highSum_white F] with x h using
      ⟨fun i hi => h.supports i (fun hu => hi (sub hu)), h.nonneg, slots ▸ h.positive⟩

end XP
end OAI.NumberTheory.Langlands.LatticeModifications
