module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ColumnBounds

/-!
# Approximation by meromorphic sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Line
open Real (exp log)

variable [IsSurface S] {x : S} {z : ℂ}
variable {L : Line S} {f g h : S → ℂ}
variable {κ : Type} {P : κ → Port S} {s : Seed S κ} {i j : κ}

/-- A rational cutoff by powering. -/
lemma stencil_gate {r R ε : ℝ} (hr : 0 < r) (hrR : r < R) (hε : 0 < ε) :
    ∃ F : ℂ → ℂ, (∀ z, MeromorphicAt F z) ∧
      (∀ z, ‖z‖ ≤ r → AnalyticAt ℂ F z ∧ ‖F z - 1‖ ≤ ε) ∧
      ∀ z, R ≤ ‖z‖ → AnalyticAt ℂ F z ∧ ‖F z‖ ≤ ε := by
  obtain ⟨a,ha,haR⟩ := exists_between hrR
  have h₀ := hr.trans ha
  have hR := hr.trans hrR
  obtain ⟨n,h₁,h₂⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity) ((div_lt_one h₀).mpr ha)).eventually
      (gt_mem_nhds (show 0 < ε/(1+ε) by positivity)) |>.and
      ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div h₀).mpr haR)).eventually
        (eventually_gt_atTop (1 + ε⁻¹)))).exists
  change (r/a)^n < _ at h₁
  change _ < (R/a)^n at h₂
  let W := fun z : ℂ => (z/a)^n
  have an (z : ℂ) : AnalyticAt ℂ (fun z => 1 - W z) z :=
    analyticAt_const.sub (analyticAt_id.div_const.pow _)
  have norm (z) : ‖W z‖ = (‖z‖/a)^n := by simp [W,abs_of_pos h₀]
  refine ⟨_,fun z => (an z).meromorphicAt.inv, fun z hz => ?_, fun z hz => ?_⟩
  · have h : ‖W z‖ < _ := lt_of_le_of_lt (by rw [norm]; gcongr) h₁
    have hlo := norm_sub_norm_le 1 (W z)
    rw [norm_one] at hlo
    have hp := (sub_pos.mpr (h.trans ((div_lt_one (by positivity)).mpr (by linarith)))).trans_le hlo
    have hn := norm_pos_iff.mp hp
    refine ⟨(an z).inv hn, ?_⟩
    change ‖(1 - W z)⁻¹ - 1‖ ≤ _
    rw [← one_div, div_sub_one hn, sub_sub_cancel, norm_div, div_le_iff₀ hp]
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  · have h : _ < ‖W z‖ := lt_of_lt_of_le h₂ (by rw [norm]; gcongr)
    have hlo := norm_sub_norm_le (W z) 1
    rw [norm_one, norm_sub_rev] at hlo
    have ht : ε⁻¹ < ‖1-W z‖ := by linarith
    have hp := (inv_pos.mpr hε).trans ht
    exact ⟨(an z).inv (norm_pos_iff.mp hp), by simpa using (inv_le_comm₀ hp hε).mpr ht.le⟩

variable [CompactSpace S] [DecidableEq κ]

lemma Shade.stencil (D : Shade s P) {b : ℝ} (hb : b < D.b) (j : κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f, (∀ x, s.line.Mero f x) ∧
      ∀ i, ∀ x ∈ (puff P b i).disk, s.line.Regular f x ∧
        ‖(f / s.portFrame i) x - (if i = j then 1 else 0)‖ ≤ ε := by
  obtain ⟨c,hbc,hc⟩ := exists_between hb
  have H := D.H.puff_down hc.le
  obtain ⟨C,hC,glue⟩ := D.H.good.acyclic.clear.graft (H.legal.sound j).closed
    (D.H.legal.sound j).core_open ((P j).disk_subset_core hc)
  have := D.cp
  let δ := ε/(C*D.C*D.C + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have eq : C*(δ*D.C)*D.C + δ = ε := by
    rw [show C*(δ*D.C)*D.C + δ = δ*(C*D.C*D.C + 1) by ring]
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨F,mer,inside,outside⟩ :=
    stencil_gate (Real.exp_pos b) (Real.exp_lt_exp.mpr hbc) hδ
  let g := (F ∘ coord (P j)) * s.portFrame j
  have hs := D.H.legal.sound j
  have reg (x : S) (hx : x ∈ (puff P D.b j).disk)
      (han : AnalyticAt ℂ F (coord (P j) x)) : s.line.Regular g x :=
    (D.H.good.frame _ _ hx).1.mul ((holAt_iff_analyticAt.mpr han).comp x
      (coordCoord (p := P j) (hs.disk_target hx)).1)
  obtain ⟨f,h₁,h₂⟩ := glue (δ*D.C) (by positivity) g (by
    rintro x ⟨hx,hn⟩
    have hy := (puff P D.b j).core_subset_disk hx
    have he := outside (coord (P j) x)
      (le_of_not_ge (mt (mem_add_disk (H.legal.sound j) (hs.disk_target hy)).mpr hn))
    refine ⟨reg x hy he.1, ?_⟩
    rw [show g = _ * _ from rfl, Weight.size_mul]
    exact mul_le_mul he.2 (D.size _ _ hy).1 (Weight.nonneg ..) hδ.le)
  refine ⟨f, fun x => ?_, fun i x hx => ?_⟩
  · by_cases hx : x ∈ (puff P c j).disk
    · have ha := coordCoord (p := P j) ((H.legal.sound j).disk_target hx)
      have h : (bare S).Mero (F ∘ coord (P j)) x :=
        (bare_read ha).mpr ((mer _).comp_analyticAt (ha.read.mp ha.1))
      simpa [g] using (h₁ x hx).1.mero.add (h.mul (H.good.frame j x hx).1.mero)
    exact (h₂ x hx).1.mero
  · have hy := (P i).disk_mono hbc.le hx
    have hz := (P i).disk_mono hb.le hx
    have ne := (D.H.good.frame _ _ hz).2
    have hi := (D.size _ _ hz).2
    split
    · subst i
      have he := inside _ ((mem_add_disk ((D.H.puff_down hb.le).legal.sound j)
        (hs.disk_target hz)).mp hx)
      obtain ⟨h,k⟩ := h₁ _ hy
      refine ⟨by simpa using h.add (reg x hz he.1), ?_⟩
      rw [← eq]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (F (coord (P j) x)) _).trans
        (add_le_add ?_ he.2)
      simpa [g, sub_div, ne] using s.line.ink.ratio_le ne hi k
    · obtain ⟨h,k⟩ := h₂ _ (disjoint_left.mp (H.legal.disjoint ‹_›) hy)
      rw [sub_zero]
      exact ⟨h,(s.line.ink.ratio_le ne hi k).trans (by linarith only [eq,hδ])⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
