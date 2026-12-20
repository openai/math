/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Range
public import OAI.NumberTheory.RankCircuits.NSA.ResidueLaw

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace NSA
open Growth

private theorem maxStep (f : ℕˢ ⟶ᵢ ℝˢ) (n : ℕˢ) :
    f n ≤ f 0 ∨ ∃ i < n, f n - f 0 ≤ n * (f (i+1) - f i) := by
  standardize
  by_cases hn : n = 0
  · subst n; left; exact le_rfl
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image (Finset.range n) (fun j => f (j+1)-f j)
    (Finset.nonempty_range_iff.mpr hn)
  refine Or.inr ⟨i, Finset.mem_range.mp hi, ?_⟩
  rw [← Finset.sum_range_sub,
    (show (n:ℝ) * (f (i+1)-f i) = ∑ _ ∈ Finset.range n, (f (i+1)-f i) by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul])]
  exact Finset.sum_le_sum h

theorem run_down {g : Scale} {a : ℝˢ} (ha : g.Mod a) (f : ℕˢ → g.R)
    {n : ℕˢ} (hn : (n : ℝˢ) ≼ₐ[a] 1)
    (h : ∀ i < n, (f (i+1)).val ≤ₐ[a] (f i).val)
    (lf : Legal f := by legal) :
    (f n).val ≤ₐ[a] (f 0).val := by
  obtain ⟨v,hv⟩ := lf.approxNat (n:=n) (by trop [g.below])
  rcases maxStep v n with t | ⟨i,hi,t⟩
  · trop [hv n le_rfl,hv 0 (by standardize; omega)]
  · have : (0 : ℝˢ) ≤ n := by standardize; positivity
    trop [hv n le_rfl,hv 0 (by standardize; omega),hv i hi.le,hv (i+1) (by standardize with hi; omega),h i hi]

end NSA
end OAI.NumberTheory.RankCircuits
