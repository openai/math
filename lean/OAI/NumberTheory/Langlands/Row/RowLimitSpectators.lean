module

public import OAI.NumberTheory.Langlands.Row.Limit.RowLimit
public import OAI.NumberTheory.Langlands.LMS.StabilizeAPI

/-!
# Spectators in a full row limit
-/

namespace OAI.NumberTheory.Langlands.Row

private theorem common {D : Ac} [Tensor D] [Rows D] (A : ℕ → Row D) (n : ℕ) :
    ∃ B, ∀ k, ∃ E, k < n → Nonempty ((A k * E).Iso B) := by
  induction n with
  | zero =>
    exact ⟨1, fun k => ⟨1, fun h => (k.not_lt_zero h).elim⟩⟩
  | succ n ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨B * A n, fun k => ?_⟩
    obtain rfl | ne := eq_or_ne k n
    · exact ⟨B, fun _ => ⟨.mulComm ..⟩⟩
    obtain ⟨E, hE⟩ := h k
    refine ⟨E * A n, fun hk => ?_⟩
    obtain ⟨e⟩ := hE ((Nat.le_of_lt_succ hk).lt_of_ne ne)
    exact ⟨(Iso.mulAssoc ..).symm.trans (e.mul (.refl _))⟩

open Filter

public theorem Limit.Full.hasSpectators {ι : Type*} {u : Ultrafilter ι}
    {C : ι → Ac} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
    {D : Ac} [Tensor D] [Rows D]
    {R : Limit u C D} (h : R.Full) (ci : ∃ g : ι → ℕ, Tendsto g u atTop) :
    LMS.HasSpectators D := by
  obtain ⟨g, hg⟩ := ci
  intro A
  choose a ha using fun k => R.surj (A k)
  choose b hb using fun i => common (fun k => a k i) (g i)
  obtain ⟨B, hB, dB⟩ := h.row_of b 1 one_pos
  refine ⟨B, fun k => ?_⟩
  choose x hx using fun i => hb i k
  obtain ⟨X, hX, dX⟩ := h.row_of x _ (inv_pos.mpr (A k).dim_pos)
  have d : (A k * X).dim = B.dim := by
    rw [dim_mul, dX, dB, mul_inv_cancel₀ (A k).dim_ne_zero]
  have ev : ∀ᶠ i in u, ∃ _ : (a k i * x i).Iso (b i), True := by
    filter_upwards [hg.eventually (eventually_gt_atTop k)] with i hi
    obtain ⟨f⟩ := hx i hi
    exact ⟨f, trivial⟩
  obtain ⟨e, -⟩ := h.iso_of (R.rep_mul (ha k) hX) hB d (fun _ _ => True) ev
  exact ⟨X, ⟨e⟩⟩

end OAI.NumberTheory.Langlands.Row
