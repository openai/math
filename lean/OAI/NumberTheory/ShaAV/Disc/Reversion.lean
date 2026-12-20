module

public import OAI.NumberTheory.ShaAV.Analytic.Gauss
public import OAI.NumberTheory.ShaAV.MX.Path.Formal

/-!
# Effective reversion of multivariate series

Suppose the linear part is the identity. Bounds on the inverse are
propagated through the coefficient-stabilizing iteration defining the
formal inverse. In the nonarchimedean, unit-radius case there is no loss
of radius.
-/

public section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPowerSeries Filter

variable {ι : Type*} [Finite ι] (w : World)
  {f : ι → MvPowerSeries ι ℂ}

lemma gauss_revert (hf : Unipotent f) {r B s : ℝ}
    (hr : 0 < r) (hrB : r ≤ B)
    (hg : ∀ i, w.Gauss (fun _ => r) (f i) B)
    (hs : 0 < s) (hsmall : s ≤ r ^ 2 / (w.loss 8 * B)) (i : ι) :
    w.Gauss (fun _ => s) (revert f i) (w.loss 2 * s) := by
  have hs' : 0 < w.loss 2 * s := by mist only [hs]
  have hcut (j : ι) (d : ι →₀ ℕ) (hd : d.degree < 2) :
      coeff d (f j - X j) = 0 := by
    rw [map_sub]
    rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with h|h
    · rw [(Finsupp.degree_eq_zero_iff d).mp h, coeff_zero_eq_constantCoeff, hf.cc]
      simp
    · obtain ⟨k, rfl⟩ : d ∈ Set.range (fun a => Finsupp.single a 1) := by
        rw [Finsupp.range_single_one]
        exact h
      rw [hf.lin, sub_self]
  have hg' (j) : w.Gauss (fun _ => w.loss 2 * s) (f j - X j) s := by
    have ha : 0 < w.loss 2 * s / r := div_pos hs' hr
    have ha' : w.loss 2 * s / r ≤ 1 := by mist only [hr, hrB, hsmall]
    have h := ((hg j).sub (w.gauss_X _ j)).shrink_pow 2 (hcut j) ha ha'
    simp only [div_mul_cancel₀ _ hr.ne'] at h
    exact h.mono (by mist only [hr, hrB, hs, hsmall])
  have hit (n : ℕ) : ∀ j, w.Gauss (fun _ => s) (revertIter f n j) (w.loss 2 * s) := by
    induction n with
    | zero =>
      intro j
      rw [revertIter]
      exact (w.gauss_zero _).mono hs'.le
    | succ n ih =>
      intro j
      rw [revertIter]
      have h := (hg' j).subst ih (fun _ => hs') (hf.cc_revertIter n)
      simpa only [max_self] using (w.gauss_X (fun _ => s) j).sub h
  apply w.gauss_limit (l := (atTop : Filter ℕ)) (Eventually.of_forall fun n => hit n i)
  intro d
  filter_upwards [eventually_ge_atTop d.degree] with n hn
  exact hf.coeff_revertIter hn i

end OAI.NumberTheory.RankCircuits.EC.World
