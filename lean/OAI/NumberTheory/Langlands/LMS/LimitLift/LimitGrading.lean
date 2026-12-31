module

public import OAI.NumberTheory.Langlands.LMS.GradingRules
public import OAI.NumberTheory.Langlands.LMS.LimitLift

/-!
# Grading in ultralimits

Use the canonical split bounds (projecting onto each summand).
By tail estimates, they are bounded on bounded inputs and tame on tame inputs.
Thus the cut identities can be passed to the limit.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS.LimitLift
open Filter Topology

variable {ι : Type*} {u : Ultrafilter ι}
  {C : ι → Ac} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac} [Tensor D] [Rows D]
  {a b : ∀ i, Row (C i)} {A B : Row D}
  {T : LMS D}

section Estimates

variable (T) (h : A.Same B)

theorem tail_gr (z : T h.sum) (s : ℝ) :
    tail₂ (T.gr h z) 0 s ≤ tail₂ z 0 s := by
  apply le_of_sq_le_sq _ (tail₂_nonneg ..)
  rw [tail₂_sq, tail₂_sq]
  simpa only [gr_shift, gr_zero] using add_le_add
    (T.sqGap_gr_le h z (shift 0 s)) (T.sqGap_gr_le h 0 (shift z s))

private theorem tail_both (z : T h.sum) (s : ℝ) :
    A.dim * tail₂ (T.proj h z) 0 s ^ 2 + B.dim * tail₂ (T.rest h z) 0 s ^ 2 ≤
      h.sum.dim * tail₂ z 0 s ^ 2 := by
  rw [← tail_sum T h]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (tail₂_nonneg ..) (tail_gr T h z s) _) h.sum.dim_pos.le

private theorem sqrt_ratio {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 ≤ y)
    (h : a * x ^ 2 ≤ b * y ^ 2) : x ≤ √(b / a) * y := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀' ha]
  exact h

theorem tail_proj (z : T h.sum) (s : ℝ) :
    tail₂ (T.proj h z) 0 s ≤ √(h.sum.dim / A.dim) * tail₂ z 0 s :=
  sqrt_ratio A.dim_pos h.sum.dim_pos (tail₂_nonneg ..)
    ((le_add_of_nonneg_right (mul_nonneg B.dim_pos.le (sq_nonneg _))).trans
      (tail_both T h z s))

theorem tail_rest (z : T h.sum) (s : ℝ) :
    tail₂ (T.rest h z) 0 s ≤ √(h.sum.dim / B.dim) * tail₂ z 0 s :=
  sqrt_ratio B.dim_pos h.sum.dim_pos (tail₂_nonneg ..)
    ((le_add_of_nonneg_left (mul_nonneg A.dim_pos.le (sq_nonneg _))).trans
      (tail_both T h z s))

theorem upper (z : T h.sum) :
    z ≤ T.sum h (T.proj h z) (T.proj h.symm (T.act (.sumComm h) z)) := by
  rw [le_sum, ← T.proj_swap_le h]
  exact ⟨T.stable_proj .., le_rfl⟩

theorem lower (z : T h.sum) :
    T.sum h (T.rest h.symm (T.act (.sumComm h) z)) (T.rest h z) ≤ z := by
  rw [sum_le, ← T.le_rest_swap h]
  exact ⟨le_rfl, T.stable_rest ..⟩

end Estimates

variable {S : ∀ i, LMS (C i)}

private theorem transfer
    {x : ∀ i, S i (a i)} {y : ∀ i, S i (b i)} {r : ι → ℝ} {l : ℝ}
    (hx : BT.Bounded u x) (hr : Tendsto r u (𝓝 l))
    (h : ∀ i s, tail₂ (y i) 0 s ≤ √(r i) * tail₂ (x i) 0 s) :
    BT.Bounded u y ∧ (BT.Tame u x → BT.Tame u y) := by
  obtain ⟨k, hk⟩ := exists_gt (√l)
  have hk' := (Real.sqrt_nonneg l).trans_lt hk
  have he : ∀ᶠ i in u, ∀ s, tail₂ (y i) 0 s ≤ k * tail₂ (x i) 0 s :=
    (hr.sqrt.eventually (ge_mem_nhds hk)).mono fun i hi s =>
      (h i s).trans (mul_le_mul_of_nonneg_right hi (tail₂_nonneg ..))
  have hb : BT.Bounded u y := by
    obtain ⟨m, hm⟩ := hx
    refine ⟨k * m, ?_⟩
    filter_upwards [he, hm] with i hi hm
    have hd := hi 0
    rw [tail₂_zero, tail₂_zero, ← dist_eq_d₂, ← dist_eq_d₂] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left hm hk'.le)
  refine ⟨hb, fun ht => ⟨hb, fun ε hε => ?_⟩⟩
  obtain ⟨s, hs, hs'⟩ := ht.tails (ε / k) (div_pos hε hk')
  exact ⟨s, hs, (he.and hs').mono fun i hi => (hi.1 s).trans_lt ((lt_div_iff₀' hk').mp hi.2)⟩

private theorem rep_le {x y : ∀ i, S i (a i)} {p q : T A}
    {L : BT.Limit u (fun i => S i (a i)) (T A)}
    (hx : L.Rep x p) (hy : L.Rep y q) (h : ∀ i, x i ≤ y i) :
    p ≤ q :=
  sup_eq_right.mp (((L.rep_sup hx hy).congr
    (.of_forall fun i => sup_eq_right.mpr (h i))).unique hy)

variable (h : A.Same B) (g : ∀ i, (a i).Same (b i))
    {L : BT.Limit u (fun i => S i (a i)) (T A)}
    {K : BT.Limit u (fun i => S i (b i)) (T B)}
    {M : BT.Limit u (fun i => S i (g i).sum) (T h.sum)}
    (ha : Tendsto (fun i => (g i).sum.dim / (a i).dim) u (𝓝 (h.sum.dim / A.dim)))
    (hb : Tendsto (fun i => (g i).sum.dim / (b i).dim) u (𝓝 (h.sum.dim / B.dim)))
    (hs : ∀ {x y p q}, L.Rep x p → K.Rep y q →
      M.Rep (fun i => (S i).sum (g i) (x i) (y i)) (T.sum h p q))
    {z : ∀ i, S i (g i).sum} {w : T h.sum}
include ha hb hs

theorem grading (hz : M.Rep z w) :
    L.Rep (fun i => (S i).proj (g i) (z i)) (T.proj h w) ∧
    K.Rep (fun i => (S i).rest (g i) (z i)) (T.rest h w) := by
  obtain ⟨x, hx⟩ := (L.rep_iff _).mpr
    (transfer hz.bounded ha (fun i => tail_proj (S i) (g i) (z i))).1
  obtain ⟨y, hy⟩ := (K.rep_iff _).mpr
    (transfer hz.bounded hb (fun i => tail_rest (S i) (g i) (z i))).1
  let z' i := (S i).act (.sumComm (g i)) (z i)
  have hz' : BT.Bounded u z' := by
    obtain ⟨m, hm⟩ := hz.bounded
    refine ⟨m, hm.mono fun i hi => ?_⟩
    dsimp only [z']
    rw [← (S i).act_zero (.sumComm (g i)), (S i).dist_act]
    exact hi
  have ha' : Tendsto (fun i => (g i).symm.sum.dim / (a i).dim) u _ :=
    ha.congr' (.of_forall fun i => congrArg (· / _) (Row.Iso.sumComm (g i)).dim_eq)
  have hb' : Tendsto (fun i => (g i).symm.sum.dim / (b i).dim) u _ :=
    hb.congr' (.of_forall fun i => congrArg (· / _) (Row.Iso.sumComm (g i)).dim_eq)
  obtain ⟨s, hlo⟩ := (L.rep_iff _).mpr
    (transfer hz' ha' (fun i => tail_rest (S i) (g i).symm (z' i))).1
  obtain ⟨t, hhi⟩ := (K.rep_iff _).mpr
    (transfer hz' hb' (fun i => tail_proj (S i) (g i).symm (z' i))).1
  have low := rep_le (hs hlo hy) hz (fun i => lower ..)
  have high := rep_le hz (hs hx hhi) (fun i => upper ..)
  have heq := ((M.rep_sup hz (hs hlo hhi)).congr (.of_forall fun i =>
    (S i).sup_sum_cut (g i) (lower ..) (upper ..))).unique (hs hx hhi)
  have heq' := ((M.rep_inf hz (hs hlo hhi)).congr (.of_forall fun i =>
    (S i).inf_sum_cut (g i) (lower ..) (upper ..))).unique (hs hlo hy)
  rw [T.sup_sum_cut h low high, T.sum_inj] at heq
  rw [T.inf_sum_cut h low high, T.sum_inj] at heq'
  rw [heq.1, heq'.2]
  exact ⟨hx, hy⟩

theorem strong_grading (hz : M.Strong z w) :
    L.Strong (fun i => (S i).proj (g i) (z i)) (T.proj h w) ∧
    K.Strong (fun i => (S i).rest (g i) (z i)) (T.rest h w) :=
  let ⟨hp, hr⟩ := grading h g ha hb hs hz.rep
  ⟨⟨hp, (transfer hz.rep.bounded ha (fun i => tail_proj (S i) (g i) (z i))).2 hz.tame⟩,
    ⟨hr, (transfer hz.rep.bounded hb (fun i => tail_rest (S i) (g i) (z i))).2 hz.tame⟩⟩

end OAI.NumberTheory.Langlands.LMS.LimitLift
