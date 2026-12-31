module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Toll
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Wage

/-!
# Strip widths with a bounded toll

On the outer-then-tiny mask scan, even without attaining on charged
paths, the final narrow strip lengths as read off from a charged Lens
agree with those predicted from the free View.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane

open Filter Topology

variable {A : Type*} [GeneralizedBooleanAlgebra A] {μ : A → ℝ}
variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
  {M N : Λ} {L R : A → ℝ → ℝ → Λ} {H j : ℝ}
  {g : ℕ → Grid} {b : Law}

private theorem ap_pos (w : Zoom j g) (x : ℝ) :
    ∀ᶠ n in atTop, 0 ≤ (g n).aperture x := by
  obtain ⟨n, hn⟩ := w.root.exists
  have hj : 0 < j := hn ▸ (g n).j_pos
  exact (w.aperture_limit x).eventually (le_mem_nhds hj)

theorem Lens.strip_tape (h : Lens M L μ) (Ω : A) (w : Zoom j g) :
    Tape (scan μ Ω) (fun _ => M) (fun z => (g z.1).strip (L z.2)) where
  chop s t hst := by
    filter_upwards [(scan_fst μ Ω).eventually (ap_pos w s)] with z hz
    simpa only [Grid.strip, Grid.aperture_diff] using
      (h.reach z.2).clip hz ((g _).aperture_mono hst) (g z.1).t_pos.le

theorem View.strip_plays (h : View M L μ b) (hj : b.ok j) (Ω : A) (w : Zoom j g) :
    Plays (scan μ Ω) (fun _ => M) (fun z => (g z.1).strip (L z.2))
      (fun z => μ z.2) (b.B j) where
  toTape := h.strip_tape Ω w
  pos := scan_pos μ Ω
  lengths s t hst := by
    have ha (x : ℝ) : ∀ᶠ n in atTop, b.ok ((g n).aperture x) := by
      filter_upwards [w.root, w.ap x, ap_pos w x] with n h₁ h₂ h₃
      exact ⟨h₃, h₂.trans (h₁.le.trans hj.2)⟩
    have hc (x : ℝ) := (tendsto_const_nhds (x := t-s)).mul
      ((b.cont _ hj).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨w.aperture_limit x, ha x⟩))
    let F n := (g n).T * (b.area ((g n).aperture t) - b.area ((g n).aperture s))
    have hF : Tendsto F atTop (𝓝 ((t-s)*b.B j)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hc s) (hc t) ?_ ?_
      · filter_upwards [ha s, ha t] with n u v
        simpa [F, ← mul_assoc, mul_comm (g n).T (_ - _), Grid.aperture_diff] using
          mul_le_mul_of_nonneg_left (b.area_lower u v ((g n).aperture_mono hst)) (g n).t_pos.le
      · filter_upwards [ha s, ha t] with n u v
        simpa [F, ← mul_assoc, mul_comm (g n).T (_ - _), Grid.aperture_diff] using
          mul_le_mul_of_nonneg_left (b.area_upper u v ((g n).aperture_mono hst)) (g n).t_pos.le
    refine Tendsto.congr' ((h.strip_tape Ω w).cost hst |>.mono fun _ h' =>
      congrArg (· / _) h') ?_
    intro s' hs'
    have he : ∀ᶠ n in atTop, s' ∈ 𝓝 (F n) := hF.eventually (eventually_eventually_nhds.mpr hs')
    refine eventually_curry_iff.mpr ?_
    filter_upwards [ha s, ha t, he] with n u v hn
    have t₁ := (h.sec u v ((g n).aperture_mono hst)
      (g n).t_pos.le).mono_left (Mask.lit_mono μ (Mask.bits_le Ω))
    simp only [Grid.aperture_diff] at t₁
    exact t₁.eventually hn

theorem Toll.strip_plays (e : Toll M L N R H)
    (h : Lens M L μ) (f : View N R μ b) (hj : b.ok j) (Ω : A) (w : Zoom j g) :
    Plays (scan μ Ω) (fun _ => M) (fun z => (g z.1).strip (L z.2))
      (fun z => μ z.2) (b.B j) := by
  have hh := neg_nonpos.mpr e.nonneg
  apply (f.strip_plays hj Ω w).change (h.strip_tape Ω w) e.nonneg
  · exact .of_forall fun _ => e.lo
  · exact .of_forall fun _ => (shift_le _ hh).trans e.base
  · intro t
    filter_upwards [(scan_fst μ Ω).eventually (ap_pos w t)] with i hi
    exact e.owes hi (g i.1).t_pos.le i.2
  · intro t
    filter_upwards [(scan_fst μ Ω).eventually (ap_pos w t)] with i hi
    exact (shift_le _ hh).trans (e.pay hi (g i.1).t_pos.le i.2)

end OAI.NumberTheory.Langlands.LatticeModifications.Pane
