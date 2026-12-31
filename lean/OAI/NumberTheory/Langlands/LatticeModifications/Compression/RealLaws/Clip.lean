module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RealAPI
import OAI.NumberTheory.Langlands.FinLaw.Rare

/-!
# Comparing messages with clipping

Paper 4, `rates:coarse`, endgame after using the truncated (clipped)
matching cost. Bridge to `RealAPI` by splitting off an exceptional reading.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands


namespace LatticeModifications.Compression

open EN Real

variable {ι B : Type} [Fintype ι] [AddCommGroup B]
variable {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
variable {Z : Type} [MetricSpace Z] [Nonempty Z]
variable {C w T : ℝ} {m m' : Msg ι B M} {J : Mark ι B D} {x : State H D.lab}
  {P : Readout H M Z}

theorem RealLaws.clip (h : RealLaws C w m J T x P) (h' : RealLaws C w m' J T x P)
    (hc : 0 ≤ C) (ht : 0 ≤ T) (σ : m'.σ = m.σ) (u : m'.smooth = m.smooth)
    (tag : ∀ v, (m'.m v).2 = (m.m v).2)
    {ε : ℝ} (mean : (FinLaw.unif M).expect
      (fun v => min 1 (‖scaled m.σ ((m'.m v).1 - (m.m v).1)‖)) ≤ ε) :
    dist (observe P m J T x) (observe P m' J T x) ≤
      C * dimCost ι * ε ^ (1 / 3 : ℝ) * T * √w +
      C * √(ε * (1 + log (Nat.card M))) * T * √w := by
  let q := FinLaw.unif M
  let d (v : M) := ‖scaled m.σ ((m'.m v).1 - (m.m v).1)‖
  let a := { m with m := fun v => if d v ≤ 1 then m'.m v else m.m v }
  refine (dist_triangle _ (observe P a J T x) _).trans (add_le_add ?_ ?_)
  · refine h.message a rfl rfl ?_ ?_
    · intro v
      by_cases t : d v ≤ 1 <;> simp [a, t, tag]
    · apply le_trans _ mean
      apply q.expect_mono
      intro v _
      change ‖scaled m.σ ((if d v ≤ 1 then m'.m v else m.m v).1 - (m.m v).1)‖ ≤ min 1 (d v)
      split
      · exact le_min (by assumption) le_rfl
      · have : scaled m.σ 0 = 0 := funext fun i => zero_div _
        rw [sub_self, this, norm_zero]
        exact le_min zero_le_one (norm_nonneg _)
  · rw [dist_comm]
    refine (h'.entropy a σ.symm u.symm).trans ?_
    have hn : 0 ≤ log (Nat.card M) := log_nonneg (by exact_mod_cast Nat.card_pos)
    gcongr
    apply le_trans (FinLaw.unif_entropy_of_atom _ 0)
    gcongr
    apply le_trans _ mean
    apply q.expect_mono
    intro v _
    by_cases t : a.m v - m'.m v = 0
    · rw [Set.indicator_of_notMem (by exact not_not_intro t)]
      exact le_min zero_le_one (norm_nonneg _)
    · rw [Set.indicator_of_mem (by exact t)]
      have : ¬ d v ≤ 1 := fun hv => t (by simp [a,hv])
      exact le_min le_rfl (le_of_not_ge this)

end LatticeModifications.Compression
end OAI.NumberTheory.Langlands
