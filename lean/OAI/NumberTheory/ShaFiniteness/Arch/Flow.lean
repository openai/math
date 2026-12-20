module

public import OAI.NumberTheory.ShaFiniteness.Arch.TestOp
public import OAI.NumberTheory.ShaFiniteness.Arch.Params
public import OAI.NumberTheory.ShaFiniteness.Op.Block

/-!
# Formal-test motion on coarse probe blocks

The probe offset tilt also gives bounds on the test in a
tilted-height system. This will be used for the taper and in
activation descent.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits EC NSA Pas

namespace OAI.NumberTheory.ShaFiniteness

open Arch Jets Op

namespace Arch

variable {D : Script} {ι : Type} [LinearOrder ι]

structure Flow (b : D.S ⟶ᵢ fixed ι) (a : ι → ℝ) (δ : ℝ) (A : D.R) : Prop where
  good : A.Good D.n
  zero {i j} : j < i → block b i * A * block b j = 0
  cost {i j} : i ≤ j → (block b i * A * block b j).cost D.n ≤ a i - a j + δ

private lemma flow_of_coeff {b : D.S ⟶ᵢ fixed ι} {a : ι → ℝ} {δ : ℝ} {A : D.R}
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

@[money_unfold] def fund (u : Param) (s : ℝ) := s * u.L ^ 4

def depth (u : Param) (s : ℝ) (i : Fin (rows u)) := fund u s * tilt _ i

variable {u : Param} {s : ℝ}

lemma fund_pos (u : Param) (hs : 0 < s) : 0 < fund u s := by money

lemma depth_anti (hs : 0 < s) : Antitone (depth u s) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (tilt_strictAnti.antitone h) (fund_pos _ hs).le

open Param

private lemma price {i : Fin u.cap} (hs : 0 < s) {n j k : ℕ} (hn : 0 < (n : ℝ))
    (hj : (j : ℝ) ≤ 2 * (n * u.jScale s (some i)))
    (hk : (k : ℝ) ≤ 2 * (n * (s * u.L ^ 2)))
    {x y : Fin k} (h : x ≤ y) :
    (j + (y.val : ℝ) - x.val) * u.L^2 ≤
      n * (depth u s (bucketStd (rows u) k x) - depth u s (bucketStd (rows u) k y) +
        fund u s * blur u) := by
  let R (z : Fin k) := tilt _ (bucketStd (rows u) k z)
  have hk' : (0 : ℝ) < k := by exact_mod_cast Fin.pos x
  have hdiff : r0 * ((y.val : ℝ) - x.val) / k ≤ R x - R y + r0 / rows u := by
    rw [mul_sub, sub_div]
    linear_combination
        (bucketStd_tilt_bounds (rows u) x).1 + (bucketStd_tilt_bounds (rows u) y).2
  have hr : 0 ≤ R x - R y :=
    sub_nonneg.mpr (tilt_strictAnti.antitone (bucketStd_mono h))
  rw [depth,depth,← mul_sub]
  change _ ≤ (n : ℝ) * (fund u s * (R x - R y) + _)
  rw [add_sub_assoc]
  generalize (y.val : ℝ) - x.val = Y at *
  generalize R x - R y = Δ at *
  simp only [jScale] at hj
  have hj' : (j : ℝ) * u.L^2 ≤ n * fund u s * blur u / 2 := by
    money only [hs, hj, hn]
  have hsmall : r0 / rows u ≤ blur u / 2 := by money only
  have hb : 0 < blur u := by money only
  have hr0 : 0 < r0 := by money only
  have hb' : Y ≤ (Δ + blur u / 2) * (n * (s * u.L^2)) := by
    calc
      _ ≤ ((Δ + r0 / rows u) * k) / r0 := by
        rw [le_div_iff₀ hr0, mul_comm Y]
        exact (div_le_iff₀ hk').mp hdiff
      _ ≤ _ := by
        rw [mul_div_assoc]
        gcongr
        rw [div_le_iff₀ hr0, mul_comm _ r0]
        exact hk.trans (mul_le_mul_of_nonneg_right (by money only) (by positivity))
  rw [add_mul]
  refine (add_le_add hj' (mul_le_mul_of_nonneg_right hb' (sq_nonneg _))).trans ?_
  unfold fund
  exact le_of_eq (by ring)

end Arch

namespace Jets.Workshop

variable {E : Geo} {u : Param} {D : ActData E u} {s : ℝ}
    (W : Workshop D s) (J : ArchKit D.arena) (i : Fin u.cap)

/-- Coarse bucket label. -/
def coarseProbe : D.S ⟶ᵢ fixed (Fin (rows u)) :=
  icomp (bucket (rows u) _) (hpGet W.probe)

private lemma raw_flow_bound (a b : Fin (rows u)) (x y : D.S) (g : Hy Gate)
    (hx : W.coarseProbe x = std a) (hy : W.coarseProbe y = std b)
    (h : (W.frameO J i).raw.coeff x y g ≠ 0) :
    a ≤ b ∧ Op.archBdd ((W.frameO J i).raw.coeff x y g)
      (D.n * std (depth u s a - depth u s b + fund u s * blur u)) := by
  obtain ⟨ht,hb⟩ := W.frameO_band J i x y g h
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
  exact price W.pos hn hj hk ht

lemma frameO_flow :
    Flow (D := D.script) W.coarseProbe (depth u s) (fund u s * blur u) (W.frameO J i).raw :=
  flow_of_coeff (depth_anti W.pos) (by money [W.pos]) (W.frameO_valid J i).good
    (W.raw_flow_bound J i)

lemma testO_flow {M : Type} (l : Layout u M) (β : M → ℤ) :
    Flow W.coarseProbe (depth u s) (fund u s * blur u) (W.testO J l i β) := by
  refine flow_of_coeff (depth_anti W.pos) (by money [W.pos]) (W.testO_good ..) ?_
  intro a b x y g hx hy
  rw [testO_eq, Frame.coeff_test]
  exact W.raw_flow_bound J i _ _ _ _ _ hx hy

end Jets.Workshop
end OAI.NumberTheory.ShaFiniteness
