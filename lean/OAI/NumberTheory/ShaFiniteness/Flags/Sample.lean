module

public import Mathlib.Data.Finsupp.Encodable
public import OAI.NumberTheory.ShaFiniteness.Flags.Chamber

/-!
# Countable dense chambers (for evaluations in any meter)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace Chamber

abbrev Sample := Gate × (ℕ →₀ ℚ)

def ofSample (x : Sample) : Chamber := ⟨x.1, x.2.mapRange (↑) Rat.cast_zero⟩

lemma sample_approx {X : Type*} [Flags X] (m : Meter X) (e : ℕ ↪ ℕ) (z : Chamber) :
    ∃ q : ℕ → Sample, Tendsto (fun n => m.eval ((ofSample (q n)).rename e)) atTop
      (𝓝 (m.eval (z.rename e))) := by
  have ex (x : ℝ) : ∃ u : ℕ → ℚ, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x) ∧
      (x = 0 → ∀ n, u n = 0) := by
    by_cases h : x = 0
    · exact ⟨0, by simp [h], fun _ _ => rfl⟩
    obtain ⟨u, _, _, hu⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto
      (fun _ _ => Rat.cast_le.mpr) x
    exact ⟨u, hu, fun hx => (h hx).elim⟩
  choose u lim zero using ex
  let q : ℕ → Sample := fun n => ⟨z.gate, z.vec.mapRange (u · n) (zero _ rfl n)⟩
  let a (n) := (ofSample (q n)).vec
  have sub (n) : (a n - z.vec).support ⊆ z.vec.support := by
    dsimp only [a, q, ofSample]
    exact Finsupp.support_sub.trans (Finset.union_subset
      (Finsupp.support_mapRange.trans Finsupp.support_mapRange) Finset.Subset.rfl)
  have vlim : Tendsto (fun n => varianceBits (a n - z.vec)) atTop (𝓝 0) := by
    have bit (i) : Tendsto (fun n => ((a n - z.vec) i)^2) atTop (𝓝 0) := by
      simpa [a, q, ofSample] using ((lim (z.vec i)).sub_const (z.vec i)).pow 2
    simpa [varianceBits_eq (sub _)] using (tendsto_finsetSum z.vec.support
      (fun i _ => bit i)).const_mul (Real.log 2)
  refine ⟨q, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  simp only [m.dist_eval_rename]
  change Tendsto (fun n => dist (gateAct m.action z.gate (m.dial (a n)))
      (gateAct m.action z.gate (m.dial z.vec))) _ _
  simpa [← m.dial_dist_sq, Real.sqrt_sq dist_nonneg] using (vlim.const_mul (rate X)).sqrt

end Chamber
end OAI.NumberTheory.ShaFiniteness
