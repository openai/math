module

public import OAI.NumberTheory.Transcendence.Schanuel.Signs.Potential
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Disc
import OAI.Analysis.Harmonic.Composition

/-!
# The fence maximum principle, macroscopically
-/

open OAI.Analysis

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs.Fence

open Metric Set Filter Real Growth

private theorem choose_max {n : ℕ} (hn : 0 < n) {L R : ℝ} (hL : 0 ≤ L)
    (hR : 2 + exp L ≤ R)
    {p : ℂ → ℝ} (hp : Subharmonic p (closedBall 0 1)) :
    ∃ (w z : ClosedUnitDisc) (j : ℕ), j < n ∧ ‖(R:ℂ) * z - knot n j‖ ≤ exp (-(n : ℝ)) ∧
      L * (p 0 - p z) ≤ 6 * (p w - p z) := by
  have hR' : 0 < R := by linarith [exp_pos L]
  let f (z : ℂ) := p (z / R)
  have hm : MapsTo (fun z : ℂ => z / R) (closedBall 0 R) (closedBall 0 1) := by
    intro z hz
    simpa [norm_div, abs_of_pos hR', div_le_one hR'] using hz
  have hf : Subharmonic f (closedBall 0 R) :=
    hp.comp_analytic (fun _ _ => analyticAt_id.div_const) hm
  let t := closedBall (0 : ℂ) R
  let s := t ∩ ⋃ i : Fin n, closedBall (knot n i) (exp (-(n : ℝ)))
  have ht : IsCompact t := isCompact_closedBall ..
  have hs : IsCompact s := ht.inter_right (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
  have ne : s.Nonempty := by
    refine ⟨knot n 0, ?_, mem_iUnion.mpr ⟨⟨0, hn⟩, mem_closedBall_self (exp_pos _).le⟩⟩
    simpa [t] using (norm_knot hn).trans (show 2 ≤ R by linarith [exp_pos L])
  obtain ⟨w, hw, mw⟩ := ht.exists_isMaxOn (ne.mono inter_subset_left) hf.continuousOn
  obtain ⟨z, hz, mz⟩ := hs.exists_isMaxOn ne (hf.continuousOn.mono inter_subset_left)
  obtain ⟨j, hj⟩ := mem_iUnion.mp hz.2
  refine ⟨⟨_,hm hw⟩, ⟨_,hm hz.1⟩, j, j.isLt, ?_, ?_⟩
  · have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR'.ne'
    simpa [mul_div_cancel₀ _ hr, dist_eq_norm] using hj
  rw [show p 0 = f 0 by simp [f]]
  refine estimate hn hL hR (sub_nonneg.mpr (mw hz.1)) hf ?_ ?_
  · intro w' hw'
    rw [add_sub_cancel]
    exact mw (by simpa [t] using hw'.le)
  · intro z' hz' j' hj' hh'
    apply mz
    exact ⟨by simpa [t], mem_iUnion.mpr ⟨⟨j', hj'⟩, by simpa [dist_eq_norm]⟩⟩

variable {ι : Type*}

/--
Maximum principle passes to macroscopic values. If one has a fence bound
`Y` and a global disc bound `C`, this controls the value `X` at the center
in terms of the two bounds and the radius. One may choose different discs
for each radius.
-/
public theorem estimate_subharmonicProfile {u : Ultrafilter ι} {X Y C : RealGerm u}
    {n : ι → ℕ} (hn : ∀ i, 0 < n i)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 2 + exp L ≤ R)
    {f : (ι → ClosedUnitDisc) → RealGerm u}
    (hf : SubharmonicProfile f)
    (center : f (fun _ => ⟨0,by simp⟩) = X)
    (global : ∀ w, 0 ≤ f w ∧ f w ≤ C)
    (fence : ∀ (z : ι → ClosedUnitDisc) (j : ι → ℕ), (∀ i, j i < n i) →
        (∀ i, ‖(R:ℂ) * z i - knot (n i) (j i)‖ ≤ exp (-(n i : ℝ))) → f z ≤ Y) :
    algebraMap ℝ _ L * (X - Y) ≤ 6 * C := by
  obtain ⟨p,hp,he⟩ := hf
  choose w z j hj hj' hj'' using fun i => choose_max (hn i) hL hR (hp i)
  have : algebraMap ℝ _ L * (X - f z) ≤ 6 * (f w - f z) := by
    rw [← center, ← he, ← he, ← he, ← trim_sub, ← trim_sub, ← trim_const_mul,
      ← map_ofNat (algebraMap ℝ (RealGerm u)) 6, ← trim_const_mul]
    exact trim_mono (.of_forall hj'')
  refine le_trans ?_ (this.trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (global z).1).trans (global w).2) (by norm_num)))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (fence z j hj hj') _) (by positivity)

/-- Discharge the macroscopic maximum estimate when bounds uniform as
radius increases. -/
public theorem estimate_end {u : Ultrafilter ι} {X Y C : RealGerm u}
    (hC : ∃ c : ℝ, C ≤ algebraMap ℝ _ c)
    (h : ∀ L : ℝ, 0 ≤ L → algebraMap ℝ _ L * (X - Y) ≤ 6 * C) :
    ∀ ε > (0 : ℝ), X ≤ Y + algebraMap ℝ _ ε := by
  obtain ⟨c, hc⟩ := hC
  intro ε hε
  let L := (6 * |c| + 1) / ε
  have hL : 0 < L := by dsimp only [L]; positivity
  have hLE : 6*c ≤ L*ε := by
    dsimp only [L]
    rw [div_mul_cancel₀ _ hε.ne']
    linarith [le_abs_self c]
  rw [← sub_le_iff_le_add']
  refine le_of_mul_le_mul_left ((h L hL.le).trans ?_) (by positivity)
  rw [← map_mul]
  refine le_trans ?_ ((algebraMap_strictMono _).monotone hLE)
  rw [map_mul, map_ofNat]
  gcongr

end OAI.NumberTheory.Transcendence.Schanuel.Signs.Fence
