module

public import OAI.NumberTheory.Langlands.LMS.Pricing.Kernel

/-!
# Clock rotation on one branch

Combinatorial part of the clock comparison. A clock test rotates to a
shifted copy on the bulk, up to another shift at a small boundary.
Taking this rotation only over the first branch of a sum, one can
introduce a shift on that branch.

All isomorphisms in this file are explicit composites of row isomorphisms;
we state existence so as not to name the composites. No comparisons
between composites (coherence) are needed here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Pricing

variable {C : Ac} [Tensor C] [Rows C] (S : LMS C)
  {A B D E : Row C}

open Row.Iso

private theorem reflect (e : A.Iso B) (x : S A) (y : S B) (h : S.act e x = y) :
    S.act e.symm y = x := by rw [← h, ← S.act_trans, self_trans_symm, S.act_refl]

private theorem swap (h : A.Same B) (k : B.Same D) :
    ∃ e, ∀ x y z, S.act e (S.sum (h.sumLeft k) (S.sum h x y) z) =
      S.sum ((h.trans k).sumLeft k.symm) (S.sum (h.trans k) x z) y := by
  refine ⟨(sumAssoc h k).trans (((refl A).sum (sumComm k) (h.sumRight k)).trans
    (sumAssoc (h.trans k) k.symm).symm), ?_⟩
  intro x y z
  rw [S.act_trans, S.act_sumAssoc, S.act_trans, S.act_sum, S.act_refl, S.act_sumComm]
  exact reflect S _ _ _ (S.act_sumAssoc (h.trans k) k.symm x z y)

private theorem medial (h : A.Same B) (k : B.Same D) (l : D.Same E) :
    let h' := h.trans k; let k' := k.symm; let l' := k.trans l
    ∃ e, ∀ x y z w,
      S.act e (S.sum ((h.sumLeft k).sumRight l) (S.sum h x y) (S.sum l z w)) =
        S.sum ((h'.sumLeft k').sumRight l') (S.sum h' x z) (S.sum l' y w) := by
  intro h' k' l'
  obtain ⟨e, he⟩ := swap S h k
  refine ⟨(sumAssoc (h.sumLeft k) l).symm.trans
    ((e.sum (refl E) ((h.sumLeft k).sumLeft l)).trans (sumAssoc (h'.sumLeft k') l')), ?_⟩
  intro x y z w
  rw [S.act_trans, reflect S _ _ _ (S.act_sumAssoc (h.sumLeft k) l (S.sum h x y) z w),
    S.act_trans, S.act_sum, he, S.act_refl, S.act_sumAssoc]

/-- Given `r` from a factor pair to some target, reach that pair
despite an intervening spectator. -/
theorem through (r : (A * D).Iso E) (B : Row C) :
    ∃ e, ∀ (x : S A) (y : S B) (z : S D), S.act e (S.mul (S.mul x y) z) =
      S.mul (S.act r (S.mul x z)) y := by
  refine ⟨(mulAssoc A B D).trans (((refl A).mul (mulComm B D)).trans
    ((mulAssoc A D B).symm.trans (r.mul (refl B)))), ?_⟩
  intro x y z
  rw [S.act_trans, S.act_mulAssoc, S.act_trans, S.act_mul, S.act_refl, S.act_mulComm,
    S.act_trans, reflect S _ _ _ (S.act_mulAssoc x z y), S.act_mul, S.act_refl]

theorem out (U : Row C) (k : D.Same E) : (U * D).Same (U * E) :=
  (Row.Same.refl U).mul k

/-- Perform a clock rotation only over the first branch. -/
theorem rotate [Geometry S] (h : A.Same B) (k : D.Same E)
    (r : k.sum.Iso k.sum) :
    ∃ e, ∀ x y c d s t, S.act r (S.sum k c d) = S.sum k (shift c s) (shift d t) →
      S.act e (S.mul (S.sum h x y) (S.sum k c d)) =
        S.sum (out h.sum k)
          (S.mul (S.sum h (shift x s) y) c)
          (S.mul (S.sum h (shift x t) y) d) := by
  obtain ⟨m, hm⟩ := medial S (out A k) (h.mul k.symm) (out B k)
  let g := (sumMul h D).sum (sumMul h E) (out h.sum k)
  let f := (((refl A).mul r).trans (mulSum A k)).sum (mulSum B k) (h.mul .rfl)
  refine ⟨(sumMul h k.sum).trans (f.trans (m.trans g.symm)), ?_⟩
  intro x y c d s t hr
  unfold f
  rw [S.act_trans, S.act_sumMul, S.act_trans, S.act_sum, S.act_trans, S.act_trans,
    S.act_mul, S.act_refl, hr, S.act_mulSum, S.act_mulSum, hm]
  apply reflect
  unfold g
  rw [S.act_sum, S.act_sumMul, S.act_sumMul, S.shift_mul, S.shift_mul,
    Geometry.mul_shift, Geometry.mul_shift]

/-- Scalar-slot clock. -/
structure Dial (t : ℝ) where
  bulk : Row C
  k : bulk.Same 1
  c : S bulk
  r : ℝ
  split : S.Split c
  e : k.sum.Iso k.sum
  rot : S.act e (S.sum k c (shift 0 r)) = S.sum k (shift c t) 0

theorem dials (t : ℝ) (n : ℕ) :
    ∃ d : Dial S t, d.bulk.dim = n + 1 := by
  induction n with
  | zero =>
    exact ⟨⟨1, .rfl, 0, t, .zero _, _, S.act_sumComm .rfl 0 _⟩,
      show (1 : Row C).dim = _ by rw [Row.dim_one, Nat.cast_zero, zero_add]⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    let k' := d.k.sumLeft .rfl
    obtain ⟨e, he⟩ := swap S d.k .rfl
    have h0 : S.Split (shift (0 : S 1) d.r) := .shift (.zero _) _
    refine ⟨⟨d.k.sum, k', _, d.r + t, d.split.sum h0 d.k,
      (d.e.sum (refl 1) k').trans e, ?_⟩, ?_⟩
    · rw [S.act_trans, S.act_sum, d.rot, S.act_refl, he, ← S.sum_shift, shift_shift]
    · change d.k.sum.dim = _
      rw [Row.dim_sum, hd, Row.dim_one, Nat.cast_succ]

end OAI.NumberTheory.Langlands.LMS.Pricing

/-!
# Robust comparisons and clock transfer

An auxiliary comparison score `s x y m` must certify (within a tolerance)
a lower bound on the kernel fee difference, robust to perturbing the test
in a given radius. It must also survive spectators and average over sums.
Actual application builds the score from fee differences by **subtracting**
quadratic errors measured by finite-time ray flows from prescribed bases.

Suppose the score is good at a two-block step test comparing `x,y`, where
`y` is a direct sum on the same two blocks. On the other steps it must be
bounded below. Rotate a clock on the first block to preserve the score on
the bulk, with negligible boundary loss. This preserves `y` padded with
a clock origin. Testing with this rotation applied also to an arbitrary
test (even in the presence of a spectator) gives a transfer of **all**
floor witnesses for the price.

See Paper 7 wave-gaussian G3 comparator proof midpoint; adaptations
to a single-copy clock transfer and robust comparisons.
-/

namespace OAI.NumberTheory.Langlands.LMS.Pricing

variable {C : Ac} [Tensor C] [Rows C]

structure Score (S : LMS C) where
  s {A} : S A → S A → S A → ℝ
  mul {A B} (x y : S A) (u : S B) {m n} (hm : S.Split m) (hn : S.Split n) :
    s (S.mul x u) (S.mul y u) (S.mul m n) = s x y m
  sum {A B} (h : Row.Same A B) (x y : S A) (x' y' : S B) {m n}
      (hm : S.Split m) (hn : S.Split n) :
    h.sum.dim * s (S.sum h x x') (S.sum h y y') (S.sum h m n) =
      A.dim * s x y m + B.dim * s x' y' n

variable {S : LMS C} {A B : Row C}

def tick (h : A.Same B) (t : ℝ) : S h.sum := S.sum h (shift 0 t) 0

theorem tick_split (h : A.Same B) (t) : S.Split (tick h t) :=
  .sum (.shift (.zero _) t) (.zero _) h

def Score.Robust (s : Score S) (k : Kernel S) (r ε : ℝ) : Prop :=
  ∀ {D} (x y : S D) {m n}, S.Split m → S.Split n → dist m n ≤ r →
    s.s x y m ≤ k.fee x n - k.fee y n + ε

structure Kernel.Compare (k : Kernel S) (h : A.Same B) (x y : S h.sum) (δ : ℝ) : Prop where
  zero {D} {m : S D} (hm : S.Split m) : k.fee 0 m = 0
  robust (r : ℝ) (hr : 0 ≤ r) (ε : ℝ) (he : 0 < ε) :
    ∃ s : Score S, s.Robust k r ε ∧
      (∃ b, ∀ t, b ≤ s.s x y (tick h t)) ∧ ∃ t, δ - ε ≤ s.s x y (tick h t)

variable [Geometry S] {h : A.Same B} {x y : S h.sum} {s : Score S}

private theorem amplify
    {a : S A} {b : S B} (hy : y = S.sum h a b)
    {d t c : ℝ} (good : d < s.s x y (tick h t))
    (bound : ∀ t, c ≤ s.s x y (tick h t)) :
    ∃ (E U : Row C) (clock : S E) (x' y' m : S U) (e : (h.sum * E).Iso U),
      S.Split clock ∧ S.Split m ∧
      S.orbit x' = S.orbit x * S.orbit (0 : S E) ∧
      S.act e (S.mul y 0) = y' ∧
      S.act e (S.mul 0 clock) = m ∧
      d ≤ s.s x' y' m := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((d - c) / (s.s x y (tick h t) - d))
  rw [div_lt_iff₀ (sub_pos.mpr good)] at hn
  obtain ⟨w, hw⟩ := dials S t n
  obtain ⟨e, he⟩ := rotate S h w.k w.e
  have hz : S.Split (shift (0 : S 1) w.r) := .shift (.zero _) _
  have hL := Geometry.split_mul (tick_split h t) w.split
  have hR := Geometry.split_mul (tick_split h (-w.r)) hz
  let l := out h.sum w.k
  refine ⟨w.k.sum, l.sum, _, S.sum l (S.mul x 0) (S.mul x 0),
    S.sum l (S.mul y 0) (S.mul y 0), _, e, w.split.sum hz w.k, hL.sum hR l,
    ?_, ?_, ?_, ?_⟩
  · rw [← S.act_mulSum w.k, S.sum_zero_zero, S.orbit_act, S.orbit_mul]
  · rw [hy]
    simpa only [shift_zero, S.sum_zero_zero] using
      he a b 0 0 0 0 (by rw [shift_zero, shift_zero, S.sum_zero_zero, S.act_zero])
  · have eq := he 0 0 w.c (shift 0 w.r) t (-w.r)
      (by rw [shift_shift, add_neg_cancel, shift_zero]; exact w.rot)
    rw [S.sum_zero_zero] at eq
    exact eq
  · rw [← mul_le_mul_iff_right₀ l.sum.dim_pos, s.sum l _ _ _ _ hL hR,
      s.mul _ _ _ (tick_split _ _) w.split, s.mul _ _ _ (tick_split _ _) hz,
      Row.dim_sum l, Row.dim_mul, Row.dim_mul, Row.dim_one, hw, mul_one]
    have le : (n + 1 + 1 : ℝ) * d ≤ (n + 1 : ℝ) * s.s x y (tick h t) +
        s.s x y (tick h (-w.r)) := by
      linarith only [hn, good, bound (-w.r)]
    linarith only [mul_le_mul_of_nonneg_left le h.sum.dim_pos.le]

private theorem one_tick {a : S A} {b : S B} (hy : y = S.sum h a b)
    {k : Kernel S} {δ d : ℝ} (comp : k.Compare h x y δ) (hd : d < δ)
    {N} (z : S N) {n} (hn : S.Split n) :
    ∃ E T, ∃ x₀ m₀ : S T, S.Split m₀ ∧
      S.orbit x₀ = S.orbit x * S.orbit z * S.orbit (0 : S E) ∧
      k.fee (S.mul y z) n + d ≤ k.fee x₀ m₀ := by
  let ε := (δ - d) / 3
  obtain ⟨s, hr, ⟨c, hc⟩, t, ht⟩ :=
    comp.robust (dist 0 n) dist_nonneg ε (by unfold ε; linarith)
  have good : d + ε < s.s x y (tick h t) := by unfold ε at *; linarith
  obtain ⟨E, U, p, x', y', m, e, hp, hm, hx, hey, hem, lower⟩ := amplify hy good hc
  obtain ⟨f, hf⟩ := through S e N
  have hm₀ := (Geometry.split_mul hn hp).act f
  refine ⟨E, _, S.mul x' z, _, hm₀, ?_, ?_⟩
  · rw [S.orbit_mul, hx, mul_right_comm]
  · have near : dist (S.mul m 0) (S.act f (S.mul n p)) ≤ dist 0 n := by
      rw [← hem, ← hf, S.mul_zero_zero, Geometry.dist_act, Geometry.dist_spec]
    have le := hr (S.mul x' z) (S.mul y' z) (Geometry.split_mul hm (.zero N)) hm₀ near
    rw [s.mul _ _ _ hm (.zero N)] at le
    have eq : k.fee (S.mul y' z) (S.act f (S.mul n p)) = k.fee (S.mul y z) n := by
      rw [← hey, ← hf, k.act _ _ (Geometry.split_mul hn hp), k.mul _ _ hn hp,
        comp.zero hp, add_zero]
    linarith only [le, lower, eq]

theorem Range.Model.price_compare
    {I : Type*} {R : Range S I} (M : R.Model)
    {a : S A} {b : S B} (hy : y = S.sum h a b) {δ : ℝ}
    (comp : ∀ i, ∃ j, R.k i ≤ R.k j ∧ (R.k j).Compare h x y δ) :
    M.price y + δ ≤ M.price x := by
  refine EReal.add_le_of_forall_lt fun _ hr _ hs => ?_
  obtain ⟨r, hx, lt⟩ := M.Q.exists_shadow hr
  obtain ⟨d, lt', hd⟩ := EReal.exists_between_coe_real hs
  refine (add_le_add lt.le lt'.le).trans ?_
  rw [← EReal.coe_add]
  refine M.Q.shadow_le ((M.Q.borrow R.joint).root_transfer d ?_ hx)
  rintro u t ⟨v, c, hv, hyf⟩
  cases u; rename_i u
  cases v; rename_i v
  rw [mul_assoc, ← S.orbit_mul u, ← S.orbit_mul, R.joint_iff] at hyf
  obtain ⟨i, n, hn, le⟩ := hyf
  obtain ⟨j, hij, hj⟩ := comp i
  obtain ⟨E, T, x₀, m, hm, hxo, transfer⟩ :=
    one_tick hy hj (EReal.coe_lt_coe_iff.mp hd) (S.mul u v) hn
  refine ⟨_, _, M.Q.safe.mul hv (M.split _ (.zero E)), ?_⟩
  rw [← mul_assoc, mul_assoc (S.orbit x), ← S.orbit_mul u, ← hxo, R.joint_iff]
  refine ⟨j, m, hm, ?_⟩
  have := le.trans (hij _ hn)
  linarith only [transfer, this]

end OAI.NumberTheory.Langlands.LMS.Pricing
