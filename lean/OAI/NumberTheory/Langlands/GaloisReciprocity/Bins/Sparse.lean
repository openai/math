module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bins
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sparse bin edges

Offsets minimizing the sum of edge penalties, by integration. Used to exhibit the
binning ultrafilter choice of P8 `con:packet-tangent` by slow diagonalization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bins

open Set MeasureTheory
open scoped ENNReal

variable {p : ℝ → ℝ≥0∞}

private theorem mean_le (b : Bins) (hp : AEMeasurable p) :
    ∫⁻ u in Ioc 0 b.mesh, ∑ j, p (u + b.edge j) ≤ ∫⁻ x, p x := by
  let s j := Ioc (b.edge j) (b.mesh + b.edge j)
  have hint j : (∫⁻ u in Ioc 0 b.mesh, p (u + b.edge j)) = ∫⁻ x in s j, p x := by
    have he : Ioc 0 b.mesh = (fun u => u + b.edge j) ⁻¹' s j := by
      ext
      simp [s]
    rw [he]
    exact ((measurePreserving_add_right volume _).restrict_preimage
      measurableSet_Ioc).lintegral_comp_emb (MeasurableEquiv.addRight _).measurableEmbedding p
  have hm j : MeasurableSet (s j) := measurableSet_Ioc
  have hd : Pairwise (Function.onFun Disjoint s) := by
    apply Pairwise.of_lt
    intro i j h
    exact disjoint_left.mpr fun x hx hy =>
      hx.1.not_ge (hy.2.trans (by rw [add_comm]; exact b.sep h))
  have hi := lintegral_iUnion (μ := volume) hm hd p
  rw [tsum_fintype] at hi
  rw [lintegral_finsetSum']
  · simp_rw [hint]
    exact hi.ge.trans (setLIntegral_le_lintegral _ _)
  · exact fun j _ => (hp.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume _).quasiMeasurePreserving).restrict

/-- Pick bins of prescribed mesh, covering any interval, with total edge penalty
small. -/
theorem exists_sparse (hp : AEMeasurable p) {d : ℝ} (hd : 0 < d) {ε : ℝ≥0∞}
    (h : (∫⁻ x, p x) < ε * ENNReal.ofReal d) (R : ℝ) :
    ∃ b : Bins, b.mesh = d ∧ b.Covers R ∧ ∑ j, p (b.edge j) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * R / d)
  rw [div_lt_iff₀ hd] at hn
  let b : Bins := ⟨n+1, R, d, n.succ_pos, hd⟩
  have good : ∃ u ∈ Ioc 0 b.mesh, ∑ j, p (u + b.edge j) < ε := by
    by_contra! bad
    apply h.not_ge
    rw [show ENNReal.ofReal d = volume (Ioc 0 b.mesh) by rw [Real.volume_Ioc, sub_zero],
      ← setLIntegral_const]
    exact (setLIntegral_mono' measurableSet_Ioc bad).trans (mean_le b hp)
  obtain ⟨u, hu, hu'⟩ := good
  let c := { b with start := u + b.start }
  refine ⟨c, rfl, ⟨?_, ?_⟩, ?_⟩
  · rw [edge_zero]
    exact lt_add_of_pos_left _ hu.1
  · rw [edge, Fin.val_last]
    change u + R - (n+1 : ℕ) * d ≤ -R
    rw [Nat.cast_add, Nat.cast_one]
    linarith [show u ≤ d from hu.2]
  · have he : c.edge = fun j => u + b.edge j :=
      funext fun _ => add_sub_assoc _ _ _
    rw [he]
    exact hu'

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bins
