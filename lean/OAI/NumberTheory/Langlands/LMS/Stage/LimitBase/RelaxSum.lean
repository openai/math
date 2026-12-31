module

public import OAI.NumberTheory.Langlands.LMS.Stage.LimitBase.Relax
import OAI.NumberTheory.Langlands.LMS.Recovery
import OAI.NumberTheory.Langlands.BT.LimitComplete
import OAI.NumberTheory.Langlands.LMS.Basic

/-! # Recovery of additivity on sums -/

public section

namespace OAI.NumberTheory.Langlands.LMS.Stage.LimitBase
open Filter Topology

private lemma dist_split {C : Ac} [Tensor C] [Rows C]
    (G : LMS C) {A B} (h : Row.Same A B)
    (x x' : G A) (y y' : G B) :
    dist (G.sum h x y) (G.sum h x' y') ^ 2 =
      A.dim / h.sum.dim * dist x x' ^ 2 + B.dim / h.sum.dim * dist y y' ^ 2 := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    eq_div_iff h.sum.dim_ne_zero, mul_comm]
  exact G.dist_sum_sq ..

private lemma norm_split {C : Ac} [Tensor C] [Rows C]
    (G : LMS C) {A B} (h : Row.Same A B)
    (x : G A) (y : G B) :
    dist (G.sum h x y) 0 =
      √(A.dim / h.sum.dim * dist x 0 ^ 2 + B.dim / h.sum.dim * dist y 0 ^ 2) := by
  rw [← dist_split, G.sum_zero_zero, Real.sqrt_sq dist_nonneg]

variable {ι : Type*} {U : Ultrafilter ι}

private lemma vanishes {r d e : ι → ℝ} {s : ℝ}
    (hr : Tendsto r U (𝓝 s)) (hs : 0 < s) (pos : ∀ i, 0 < r i)
    (hd : ∀ i, 0 ≤ d i) (he : Tendsto e U (𝓝 0))
    (le : ∀ i, r i * d i ^ 2 ≤ e i ^ 2) :
    Tendsto d U (𝓝 0) := by
  have lim : Tendsto (fun i => √(e i ^ 2 / r i)) U (𝓝 0) := by
    simpa using ((he.pow 2).div hr hs.ne').sqrt
  refine squeeze_zero hd (fun i => ?_) lim
  rw [← Real.sqrt_sq (hd i)]
  exact Real.sqrt_le_sqrt ((le_div_iff₀' (pos i)).mpr (le i))

variable {C : ι → Ac} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac} [Tensor D] [Rows D] {V : Type*} {n : V → ℝ}
  {R : Row.Limit U C D} {S : ∀ i, Stage (C i) n} (P : LimitBase R S)
  {A B : Row D} {a b : ∀ i, Row (C i)}

private lemma strong_sum {ha : R.Rep a A} {hb : R.Rep b B}
    {x y X Y} (hx : (P.gen.row ha).Strong x X) (hy : (P.gen.row hb).Strong y Y)
    (h : A.Same B) (g : ∀ i, (a i).Same (b i)) :
    (P.gen.row (R.rep_sum ha hb h g)).Strong (fun i => (S i).G.sum (g i) (x i) (y i))
      (P.G.sum h X Y) := by
  rw [(P.gen.rep_sum hx.rep hy.rep h g).strong_iff]
  simp_rw [norm_split]
  have hs := R.rep_sum ha hb h g
  have tx := (hx.rep.strong_iff.mp hx).pow 2
  have ty := (hy.rep.strong_iff.mp hy).pow 2
  exact (((R.tendsto_ratio ha hs h.left).mul tx).add
    ((R.tendsto_ratio hb hs h.right).mul ty)).sqrt

variable [(UFrame.mk U).CI]

private lemma tiny (U : Ultrafilter ι) [(UFrame.mk U).CI] :
    ∃ ε : ι → ℝ, Tendsto ε U (𝓝 0) ∧ ∀ i, 0 < ε i := by
  obtain ⟨f, hf⟩ := UFrame.CI.exists_tendsto (.mk U)
  obtain ⟨δ, _, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  exact ⟨δ ∘ f, lim.comp hf, fun i => pos _⟩

private lemma recover {ha : R.Rep a A} {hb : R.Rep b B}
    {x y X Y} (hx : (P.gen.row ha).Strong x X) (hy : (P.gen.row hb).Strong y Y)
    (h : A.Same B) (g : ∀ i, (a i).Same (b i))
    {z} (hz : (P.gen.row (R.rep_sum ha hb h g)).Strong z (P.G.sum h X Y)) :
    ∃ u v, (P.gen.row ha).Strong u X ∧ (P.gen.row hb).Strong v Y ∧
      ∀ i, (S i).ht.d (z i) ≤ (S i).ht.d ((S i).G.sum (g i) (u i) (v i)) := by
  obtain ⟨ε, lim, pos⟩ := tiny U
  choose u v le close using fun i => (S i).recover_split (g i) (x i) (y i) (z i) (pos i)
  have sumclose : Tendsto (fun i =>
      dist ((S i).G.sum (g i) (x i) (y i)) ((S i).G.sum (g i) (u i) (v i))) U (𝓝 0) := by
    have lim' := (hz.tendsto_dist (P.strong_sum hx hy h g)).add lim
    rw [dist_self, add_zero] at lim'
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => (dist_comm ..).trans_le (close i)) lim'
  have hs := R.rep_sum ha hb h g
  have pa (i) := div_pos (a i).dim_pos (g i).sum.dim_pos
  have pb (i) := div_pos (b i).dim_pos (g i).sum.dim_pos
  refine ⟨u, v, hx.of_dist ?_, hy.of_dist ?_, le⟩
  · refine vanishes (R.tendsto_ratio ha hs h.left) (div_pos A.dim_pos h.sum.dim_pos)
      pa (fun _ => dist_nonneg) sumclose fun i => ?_
    rw [dist_split]
    exact le_add_of_nonneg_right (mul_nonneg (pb i).le (sq_nonneg _))
  · refine vanishes (R.tendsto_ratio hb hs h.right) (div_pos B.dim_pos h.sum.dim_pos)
      pb (fun _ => dist_nonneg) sumclose fun i => ?_
    rw [dist_split]
    exact le_add_of_nonneg_left (mul_nonneg (pa i).le (sq_nonneg _))

lemma val_sum_prob (h : A.Same B) (X : P.G A) (Y : P.G B) :
    P.val (P.G.sum h X Y) =
      ↑(A.dim / h.sum.dim) * P.val X + ↑(B.dim / h.sum.dim) * P.val Y := by
  obtain ⟨a, ha⟩ := R.surj A
  obtain ⟨b, hb, g⟩ := R.exists_same ha h
  have hs := R.rep_sum ha hb h g
  have ta := R.tendsto_ratio ha hs h.left
  have tb := R.tendsto_ratio hb hs h.right
  have pa := div_pos A.dim_pos h.sum.dim_pos
  have pb := div_pos B.dim_pos h.sum.dim_pos
  obtain ⟨x, hx, dx⟩ := P.realize ha X
  obtain ⟨y, hy, dy⟩ := P.realize hb Y
  apply le_antisymm
  · obtain ⟨z, hz, lim⟩ := P.attain hs (P.G.sum h X Y)
    obtain ⟨u, v, hu, hv, le⟩ := P.recover hx hy h g hz
    obtain ⟨du, lu, cu⟩ := P.upper hu.rep
    obtain ⟨dv, lv, cv⟩ := P.upper hv.rep
    have bd := le_of_tendsto_of_tendsto' lim ((cu.scale ta pa).add (cv.scale tb pb)).lim
      fun i => (le i).trans_eq ((S i).d_sum_prob ..)
    exact bd.trans (add_le_add (mul_le_mul_of_nonneg_left lu (EReal.coe_pos.mpr pa).le)
      (mul_le_mul_of_nonneg_left lv (EReal.coe_pos.mpr pb).le))
  · apply P.le_val (P.gen.rep_sum hx.rep hy.rep h g)
    simp_rw [d_sum_prob]
    exact ((dx.scale ta pa).add (dy.scale tb pb)).lim

lemma val_sum (h : A.Same B) (X : P.G A) (Y : P.G B) :
    ↑h.sum.dim * P.val (P.G.sum h X Y) = ↑A.dim * P.val X + ↑B.dim * P.val Y := by
  rw [val_sum_prob, EReal.left_distrib_of_nonneg_of_ne_top
    (EReal.coe_pos.mpr h.sum.dim_pos).le (EReal.coe_ne_top _),
    ← mul_assoc, ← mul_assoc, ← EReal.coe_mul, ← EReal.coe_mul,
    mul_div_cancel₀ _ h.sum.dim_ne_zero, mul_div_cancel₀ _ h.sum.dim_ne_zero]

end OAI.NumberTheory.Langlands.LMS.Stage.LimitBase
