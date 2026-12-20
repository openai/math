module

public import OAI.NumberTheory.ShaAV.SF.Arch.TestOp
public import OAI.NumberTheory.ShaAV.SF.Arch.Params
public import OAI.NumberTheory.ShaFiniteness.Arch.Flow

/- Modified from ShaFiniteness.Arch.Flow; see also credits in ShaFiniteness. -/

/-!
# Formal-test motion on coarse probe blocks

The probe offset tilt also gives bounds on the test in a
tilted-height system. This will be used for the taper and in
activation descent.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas

namespace OAI.NumberTheory.ShaFiniteness

open Arch Jets Op

namespace Arch

variable {D : Script} {ι : Type} [LinearOrder ι]

private lemma flow_of_coeffV {b : D.S ⟶ᵢ fixed ι} {a : ι → ℝ} {δ : ℝ} {A : D.R}
    (ha : Antitone a) (hδ : 0 ≤ δ) (hA : A.Good D.n)
    (h : ∀ i j x y g, b x = std i → b y = std j → A.coeff x y g ≠ 0 →
        i ≤ j ∧ Op.archBdd (A.coeff x y g) (D.n * std (a i - a j + δ))) :
    Flow b a δ A where
  good := hA
  zero hij := block_zero _ _ _ _ fun x y g hx hy =>
    of_not_not fun he => hij.not_ge (h _ _ x y g hx hy he).1

  cost {i j} hij := by
    have hg : (block b i * A * block b j).Good D.n :=
      ((good_block ..).mul hA).mul (good_block ..)
    have hb : (block b i * A * block b j).Bdd (D.n * std (a i - a j + δ)) := by
      have hz (r : ℝˢ) : Op.archBdd (0 : Hy D.K) r := by
        standardize; simp [Real.exp_nonneg]
      rw [Op.bdd_iff]
      intro x y g
      rw [coeff_mul_block, coeff_block_mul]
      split_ifs with hy hx
      · by_cases he : A.coeff x y g = 0
        · rw [he]; exact hz _
        exact (h _ _ x y g hx hy he).2
      · exact hz _
      · exact hz _
    refine (hb.good hg.supp hg.integral ?_ (add_nonneg (sub_nonneg.mpr (ha hij)) hδ)).2
    rw [mul_comm, mul_div_cancel_right₀ _ (cast_pos D.fits.large).ne']
    exact HasSt.of_std _

@[money_unfold] def fundV (u : ParamV) (s : ℝ) := s * u.L ^ 4

def depthV (u : ParamV) (s : ℝ) (i : Fin (rowsV u)) := fundV u s * tilt _ i

variable {u : ParamV} {s : ℝ}

lemma fund_posV (u : ParamV) (hs : 0 < s) : 0 < fundV u s := by money

lemma depth_antiV (hs : 0 < s) : Antitone (depthV u s) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (tilt_strictAnti.antitone h) (fund_posV _ hs).le

open ParamV

private lemma priceV {i : Fin u.cap} (hs : 0 < s) {n j k : ℕ} (hn : 0 < (n : ℝ))
    (hj : (j : ℝ) ≤ 2 * (n * u.jScale s (some i)))
    (hk : (k : ℝ) ≤ 2 * (n * (s * u.L ^ 2)))
    {x y : Fin k} (h : x ≤ y) :
    (j + (y.val : ℝ) - x.val) * u.L^2 ≤
      n * (depthV u s (bucketStd (rowsV u) k x) - depthV u s (bucketStd (rowsV u) k y) +
        fundV u s * blurV u) := by
  let R (z : Fin k) := tilt _ (bucketStd (rowsV u) k z)
  have hk' : (0 : ℝ) < k := by exact_mod_cast Fin.pos x
  have hdiff : r0 * ((y.val : ℝ) - x.val) / k ≤ R x - R y + r0 / rowsV u := by
    rw [mul_sub, sub_div]
    linear_combination
        (bucketStd_tilt_bounds (rowsV u) x).1 + (bucketStd_tilt_bounds (rowsV u) y).2
  have hr : 0 ≤ R x - R y :=
    sub_nonneg.mpr (tilt_strictAnti.antitone (bucketStd_mono h))
  rw [depthV,depthV,← mul_sub]
  change _ ≤ (n : ℝ) * (fundV u s * (R x - R y) + _)
  rw [add_sub_assoc]
  generalize (y.val : ℝ) - x.val = Y at *
  generalize R x - R y = Δ at *
  simp only [jScale] at hj
  have hj' : (j : ℝ) * u.L^2 ≤ n * fundV u s * blurV u / 2 := by
    money only [hs, hj, hn]
  have hsmall : r0 / rowsV u ≤ blurV u / 2 := by money only
  have hb : 0 < blurV u := by money only
  have hr0 : 0 < r0 := by money only
  have hb' : Y ≤ (Δ + blurV u / 2) * (n * (s * u.L^2)) := by
    calc
      _ ≤ ((Δ + r0 / rowsV u) * k) / r0 := by
        rw [le_div_iff₀ hr0, mul_comm Y]
        exact (div_le_iff₀ hk').mp hdiff
      _ ≤ _ := by
        rw [mul_div_assoc]
        gcongr
        rw [div_le_iff₀ hr0, mul_comm _ r0]
        exact hk.trans (mul_le_mul_of_nonneg_right (by money only) (by positivity))
  rw [add_mul]
  refine (add_le_add hj' (mul_le_mul_of_nonneg_right hb' (sq_nonneg _))).trans ?_
  unfold fundV
  exact le_of_eq (by ring)

end Arch

namespace Jets.WorkshopV

variable {u : ParamV} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (J : ArchKitV D.arena) (i : Fin u.cap) (axis : Fin u.dim)

/-- Coarse bucket label. -/
def coarseProbe : D.S ⟶ᵢ fixed (Fin (rowsV u)) :=
  icomp (bucket (rowsV u) _) (hpGet W.probe)

private lemma raw_flow_bound (a b : Fin (rowsV u)) (x y : D.S) (g : Hy Gate)
    (hx : W.coarseProbe x = std a) (hy : W.coarseProbe y = std b)
    (h : (W.frameO J i axis).raw.coeff x y g ≠ 0) :
    a ≤ b ∧ Op.archBdd ((W.frameO J i axis).raw.coeff x y g)
      (D.n * std (depthV u s a - depthV u s b + fundV u s * blurV u)) := by
  obtain ⟨ht,hb⟩ := W.frameO_band J i axis x y g h
  clear h
  have hj := (u.j_sized D.large W.pos (some i)).upper
  have hk := (u.k_sized D.large W.pos).upper
  have hn := Op.cast_pos D.large
  unfold coarseProbe at hx hy
  rw [show (a ≤ b) = ★(a ≤ b) by rfl]
  standardize with ht hb hx hy hj hk hn
  rw [← hx, ← hy]
  refine ⟨bucketStd_mono ht, fun v => (hb v).trans (Real.exp_le_exp.mpr ?_)⟩
  norm_num at hj hk
  exact priceV W.pos hn hj hk ht

lemma frameO_flow :
    Flow (D := D.script) W.coarseProbe (depthV u s) (fundV u s * blurV u) (W.frameO J i axis).raw :=
  flow_of_coeffV (depth_antiV W.pos) (by money [W.pos]) (W.frameO_valid J i axis).good
    (W.raw_flow_bound J i axis)

lemma testO_flow {M : Type} (l : LayoutV u M) (β : M → ℤ) :
    Flow W.coarseProbe (depthV u s) (fundV u s * blurV u) (W.testO J l i β axis) := by
  refine flow_of_coeffV (depth_antiV W.pos) (by money [W.pos]) (W.testO_good ..) ?_
  intro a b x y g hx hy
  rw [testO_eq, FrameV.coeff_test]
  exact W.raw_flow_bound J i axis _ _ _ _ _ hx hy

end Jets.WorkshopV
end OAI.NumberTheory.ShaFiniteness
