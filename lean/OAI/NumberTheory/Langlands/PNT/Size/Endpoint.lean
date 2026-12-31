module

public import OAI.NumberTheory.Langlands.PNT.Intervals

/-! Passing through endpoint conventions. -/

public section

namespace OAI.NumberTheory.Langlands.PNT
open Real Set Filter
open scoped Topology

namespace Size

variable {ι : Type} (S : Size ι) {b : ℝ} {J : Set ℝ}

lemma window_cut_approx (hb : 0 ≤ b) (hJ : Cut b J) :
    ∃ l : Filter ℝ, l.NeBot ∧ l ≤ 𝓝 b ∧
      ∀ᶠ t in l, 0 ≤ t ∧ S.window (Iic t) = S.window J := by
  by_cases he : S.window (Iic b) = S.window J
  · exact ⟨pure b, inferInstance, pure_le_nhds _, eventually_pure.mpr ⟨hb, he⟩⟩
  have : ∃ i : ι, S.L i ≤ b ∧ S.L i ∉ J := by
    by_contra! h
    apply he
    ext i
    rw [S.mem_window bddAbove_Iic, S.mem_window hJ.bddAbove]
    exact ⟨h i, fun hx => hJ.upper hx⟩
  obtain ⟨i, hi, hm⟩ := this
  have hb' := (S.L_pos i).trans_le hi
  have hbJ : b ∉ J := by
    rcases hi.eq_or_lt with he|hlt
    · exact he ▸ hm
    · exact (hm (hJ.lower hlt)).elim
  have hev : ∀ᶠ t in 𝓝 b, ∀ j ∈ S.L ⁻¹' J, S.L j < t :=
    (eventually_all_finite (S.finite_window hJ.bddAbove)).mpr fun _ hj =>
      eventually_gt_nhds ((hJ.upper hj).lt_of_ne (by rintro he; exact hbJ (he ▸ hj)))
  refine ⟨𝓝[<] b, inferInstance, nhdsWithin_le_nhds, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds hb').filter_mono nhdsWithin_le_nhds] with t ht ht' ht0
  refine ⟨ht0.le, ?_⟩
  ext j
  rw [S.mem_window bddAbove_Iic, S.mem_window hJ.bddAbove, mem_Iic]
  exact ⟨fun hj => hJ.lower (lt_of_le_of_lt hj ht), fun hj => (ht' _ hj).le⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w : ι → E} {d : E}

/-- Any continuous error upper bound for theta holds with either endpoint. -/
lemma norm_total_cut {D : ℝ → ℝ} (hc : Continuous D)
    (h : ∀ t : ℝ, 0 ≤ t → ‖S.theta w (exp t) - exp t • d‖ ≤ D t)
    (hb : 0 ≤ b) (hJ : Cut b J) :
    ‖S.total w J - exp b • d‖ ≤ D b := by
  obtain ⟨l, hl, hl', hev⟩ := S.window_cut_approx hb hJ
  have hc' : Continuous fun t => ‖S.total w J - exp t • d‖ := by fun_prop
  refine le_of_tendsto_of_tendsto ((hc'.tendsto b).mono_left hl')
    ((hc.tendsto b).mono_left hl') ?_
  filter_upwards [hev] with t ht
  show ‖S.total w J - exp t • d‖ ≤ _
  have he : S.total w J = S.total w (Iic t) := by simp only [total, ht.2]
  rw [he, total_Iic]
  exact h _ ht.1

lemma norm_total_window {D : ℝ → ℝ} (hc : Continuous D)
    (h : ∀ t : ℝ, 0 ≤ t → ‖S.theta w (exp t) - exp t • d‖ ≤ D t)
    {a : ℝ} {s : Set ℝ} (hs : Window a b s) (ha : 0 ≤ a) :
    ‖S.total w s - (exp b - exp a) • d‖ ≤ D b + D a := by
  obtain ⟨I, J, hI, hJ, hIJ, rfl⟩ := hs.exists_cuts
  rw [S.total_sdiff w hIJ hJ.bddAbove, sub_smul, sub_sub_sub_comm]
  exact (norm_sub_le ..).trans (add_le_add (S.norm_total_cut hc h (ha.trans hs.le) hJ)
    (S.norm_total_cut hc h ha hI))

end Size

end OAI.NumberTheory.Langlands.PNT
