module

public import OAI.NumberTheory.Langlands.LatticeModifications.DirSpace.Chow
public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Root
public import OAI.NumberTheory.Langlands.AG.WP.Chow
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Peak mass (integer vertical grading, WP of lines over direction space) -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Vol

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    {X : Space k} {ι : Type} [Fintype ι]

theorem _root_.OAI.NumberTheory.Langlands.AG.WP.integral_eq_contact [WP.WPChowAPI k] (w : WP.Weights ι)
    {E : ι → QC X} (hE : ∀ i, (E i).HasRank 1) {h : ℝ} (hh : 0 < h)
    (deg : RA X →ₗ[ℝ] ℝ) (d : ℕ) (H : RA X) {j : ℝ} (hj : 0 ≤ j) :
    deg (RA.integral (flatOp (WP.π w E)) (dp (Fintype.card ι + d)
      (RA.pull (WP.π w E) H + j • WP.xi w E h))) =
      contact d deg H (fun i => RA.of (chern (E i) 1)) (w.speed h) j := by
  have g := WP.normalization w hE hh
  have hp := WP.bproper w (fun i => (hE i).isBundle)
  exact vertical_eq_contact _ _ (RA.integral_pull_mul _ hp) _ _ (w.speed_pos hh)
    g.small g.top g.rel deg d H hj

namespace DirSpace

variable (w : WP.Weights ι) (E : ι → QC X)

abbrev flares (i : ι) := (O1 E i).sheaf
abbrev peak := WP.space w (flares E)
abbrev peakProj : peak w E ⟶ X := WP.π w (flares E) ≫ π E

/-- Normalized mass by integration using the peak WP bundle. -/
def peakMass (n : ι → ℕ) (d : ℕ) (H : RA X) (h j : ℝ) : RA X :=
  RA.integral (flatOp (peakProj w E)) (dp (d + ∑ i, n i)
    (RA.pull (peakProj w E) H + j • WP.xi w (flares E) h))

variable [WP.WPChowAPI k] [FlatBasic k] {E} {n : ι → ℕ}

omit [FlatBasic k] in
lemma peak_proper [GrassChowAPI k] (h : ∀ i, (E i).IsBundle) :
    BProper (peakProj w E) :=
  (WP.bproper w (fun i => (O1 E i).isLine.isBundle)).comp (bproper h)

variable (hE : ∀ i, (E i).HasRank (n i)) (hn : ∀ i, 0 < n i)

private lemma sum_rank (hn : ∀ i, 0 < n i) :
    (∑ i, n i) = Fintype.card ι + ∑ i, (n i - 1) := by
  have e : ∀ i ∈ Finset.univ, n i = 1 + (n i - 1) := fun i _ => (Nat.add_sub_of_le (hn i)).symm
  conv_lhs => rw [Finset.sum_congr rfl e]
  simp [Finset.sum_add_distrib]

include hE hn

lemma peak_flat [GrassChowAPI k] :
    BFlat (peakProj w E) (∑ i, n i) := by
  rw [sum_rank hn]
  exact (WP.bflat_line w (fun i => (O1 E i).isLine)).comp (bsmooth hE).flat

variable {h : ℝ} (hh : 0 < h) (d : ℕ) (H : RA X) {j : ℝ} (hj : 0 ≤ j)
include hh hj

theorem peakMass_volume [GrassChowAPI k] (deg : RA X →ₗ[ℝ] ℝ) :
    deg (peakMass w E n d H h j) =
      volume E n d deg H (w.speed h) j := by
  have hF (i : ι) : (flares E i).HasRank 1 := (O1 E i).isLine
  have hp := WP.bproper w (fun i => (hF i).isBundle)
  have hp' := bproper (fun i => (hE i).isBundle)
  rw [peakMass, sum_rank hn, add_left_comm d, peakProj,
    ← flatOp_thenAs (bsmooth hE).flat (WP.bflat_line w hF) rfl,
    RA.integral_thenAs _ _ hp' hp, RA.pull_comp]
  exact WP.integral_eq_contact w hF hh
    (deg ∘ₗ RA.integral (flatOp (π E))) (dirDim n d) _ hj

theorem peakMass_eq [ProjChowAPI k] [ChernAPI k] :
    peakMass w E n d H h j =
      seriesCap (∑ i, n i) d H (widthSeries n (w.speed h) (s E)) j := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro deg
  rw [map_sub, sub_eq_zero, peakMass_volume w hE hn hh d H hj deg,
    volume_eq_seriesCap hE hn d deg H (w.speed_pos hh) hj]

end DirSpace
end OAI.NumberTheory.Langlands.LatticeModifications
