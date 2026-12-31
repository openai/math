module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Debit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Voyage

/-!
# Vanishing debit at a trace limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

namespace Voyage

open Filter ArithmeticGeometry.Langlands.Adic

variable {Ω Ξ I J : Type} {n : I → ℝ} {U : UFrame J} {k : J → ℝ}
    {Z : J → AR.Ladder n (Ω × Ξ)} {W : AR.Ladder n (Ω × Ξ)}
    {x : ∀ i, ((Z i).R 0).C} {y : (W.R 0).C} {t : AR.TraceLadder U k Z x W y}
    {p : ℕ} [Fact p.Prime] {Key : Drift p → Type*} {G : Type}
    {r : Slate G Key} {s : Shot r.q} {v : I}
    {Fs : Uneven U (fun i => CellFlow ((Z i).step 0) v (x i) r s)}
    {F : CellFlow (W.step 0) v y r s}

theorem Joins.dry (hf : Joins t Fs F)
    (us : ∀ i, s.B → Win.Raw (left (Z i) v (x i)) r.w)
    (u : ∀ i, Win.Raw (left (Z i) v (x i)) r.v)
    (call : J → s.B → ℝ)
    (hc : ∀ i hi, debit (Fs.val i hi) (us i) (u i) ≤ r.v / r.w * s.B.avg (call i))
    (he : ∀ b, Tendsto (fun i => k i * call i b) U.f (nhds 0)) :
    F.map (fun b => leftRaw (W.step 0) v y (deck t v r.w (fun i => us i b))) ≤
      leftRaw (W.step 0) v y (deck t v r.v u) := by
  apply hf.le_deck us u (ε := fun i => r.v / r.w * s.B.avg (fun b => k i * call i b))
  · simpa only [Shares.avg, mul_zero, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun b _ => (he b).const_mul (s.B.wt b).val)).const_mul
        (r.v.val / r.w.val)
  · filter_upwards [t.base.gen.nonneg] with i hi
    intro ho
    rw [Rack.Ark.avg_mul_left, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hc i ho) hi

end Voyage
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
