module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Slip
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Scatter

-- private exact substantial pairwise rebalancing reuse (self)

/-!
 Proof via RayBins: coarsen from larger rate below conditional entropy.
 Marginal proof words-change step as in Scatter.marginal.
 Credits to manuscripts (AEP reference Cover & Thomas) and
 project credits.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Slip

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation Bins Compression Filter Topology
open scoped Alphabet

theorem rebalancings : Rebalancings where
  marginal := by
    intro _ X Y Z M _ _ _ _ f g hf d a
    obtain ⟨a',k,h⟩ := rebalance a d
    have e : changed (fun x => a (f x)) (fun x => a' (f x)) = changed a a' := by
      rw [changed, changed, ← hf, Law.prob_map]
    exact ⟨error_first hf _ _, a', k, h, by rw [← e]; exact error_change ..⟩
  pair := patch_pair
  coarse := Bins.coarse
  patch := Bins.patch

theorem binning : Binning := by
  intro _ X Y Z _ _ _ f g hf hg ι F _ b M _ hb h
  have bp := hb.eventually (eventually_gt_atTop 0)
  obtain ⟨R,hR,hM⟩ :
      ∃ R : ℝ, (R = 0 ∨ 0 < R ∧ R < (unif X).CE f g) ∧
      ∀ᶠ i in F, width (M i) ≤ width (Out R (b i)) := by
    rcases h with h|⟨r,lt,t⟩
    · refine ⟨0,.inl rfl, ?_⟩
      filter_upwards [h] with i hi
      exact le_trans (by simp [width,hi]) (width_nonneg _)
    · have r0 : 0 ≤ r := ge_of_tendsto' t (fun _ => div_nonneg (width_nonneg _) (by positivity))
      obtain ⟨R,l,u⟩ := exists_between lt
      have R0 := lt_of_le_of_lt r0 l
      refine ⟨R,.inr ⟨R0,u⟩, ?_⟩
      filter_upwards [bp,t.eventually_lt ((out_rate R0.le).comp hb) l] with i bp hi
      exact (div_le_div_iff_of_pos_right (by positivity) (c := (b i : ℝ))).mp hi.le
  have k := theoremBins hf hg hR
  constructor
  · filter_upwards [bp,hM] with i bp hi
    refine ⟨?_, dvd_trans (Bins.dvd hi) (k.dvd _),
      dvd_trans (mul_dvd_mul_right (Bins.dvd hi) _) (k.dvd_pair _)⟩
    have R0 := hR.elim (fun h => h.ge) (fun h => h.1.le)
    exact le_trans ((div_le_iff₀' (by positivity)).mpr (hi.trans (out_bounds R0 _).1))
      (le_sub_iff_add_le.mpr k.entropy)
  · obtain ⟨a,ha⟩ := k.exists_marginal
    choose! s hs using fun i (hi : width (M i) ≤ width (Out R (b i))) => exists_fair (Bins.dvd hi)
    refine ⟨fun i => s i ∘ a (b i), hM.mono (fun i hi => (hs i hi).comp (ha.fair _)), ?_⟩
    refine squeeze_zero' (.of_forall fun _ => error_nonneg _) ?_ (Tendsto.comp ha.good hb)
    filter_upwards [hM] with i hi
    rw [error, ← (hs i hi).prod fair_id]
    change (((unif _).map fun x => Prod.map (s i) id (shorter f a (b i) x, words g (b i) x))).TV _ ≤ _
    rw [← Law.map_map]
    exact Law.TV_map_le ..

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Slip
