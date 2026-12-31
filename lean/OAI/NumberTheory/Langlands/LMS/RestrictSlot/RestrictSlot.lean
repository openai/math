module

public import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Restriction recovered by a meet on a sum

Suppose there is a "restriction" operation on LMS points along a row morphism.
We characterize it by a shear-sum identity. In particular it contracts (in total
units), and if defined on a dense subset it extends, retaining the identity.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}

/-- `r` is the point restricted from `y`. The witness isomorphism is typically the shear
along a morphism from the smaller row into the larger. -/
def RestrictSlot (s : A.Same B) (σ : s.sum.Iso s.sum) (y : S B) (r : S A) : Prop :=
  ∀ x, S.sum s (x ⊓ r) y = S.sum s x y ⊓ S.act σ (S.sum s x y)

namespace RestrictSlot

variable {s : A.Same B} {σ : s.sum.Iso s.sum}
  {y z : S B} {r u : S A}

lemma gap_le (hy : RestrictSlot s σ y r) (hz : RestrictSlot s σ z u) :
    A.dim * gap r u ≤ B.dim * gap y z := by
  have h := gap_sup_add_gap_inf (S.sum s (r ⊔ u) y) (S.act σ (S.sum s (r ⊔ u) y))
    (S.sum s (r ⊔ u) z) (S.act σ (S.sum s (r ⊔ u) z))
  rw [← hy, ← hz, inf_eq_right.mpr le_sup_left, inf_eq_right.mpr le_sup_right, gap_act] at h
  replace h := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (gap_nonneg ..)).trans h) s.sum.dim_pos.le
  rw [gap_sum, mul_add, gap_sum, gap_self, mul_zero, zero_add] at h
  exact le_of_add_le_add_right h

lemma sqGap_le (hy : RestrictSlot s σ y r) (hz : RestrictSlot s σ z u) :
    A.dim * sqGap r u ≤ B.dim * sqGap y z := by
  have h := sqGap_sup_add_sqGap_inf (S.sum s (r ⊔ u) y) (S.act σ (S.sum s (r ⊔ u) y))
    (S.sum s (r ⊔ u) z) (S.act σ (S.sum s (r ⊔ u) z))
  rw [← hy, ← hz, inf_eq_right.mpr le_sup_left, inf_eq_right.mpr le_sup_right, sqGap_act] at h
  replace h := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (sqGap_nonneg ..)).trans h) s.sum.dim_pos.le
  rw [sqGap_sum, mul_add, sqGap_sum, sqGap_self, mul_zero, zero_add] at h
  exact le_of_add_le_add_right h

lemma dist_sq_le (hy : RestrictSlot s σ y r) (hz : RestrictSlot s σ z u) :
    A.dim * dist r u ^ 2 ≤ B.dim * dist y z ^ 2 := by
  rw [BTMetric.dist_sq, BTMetric.dist_sq, mul_add, mul_add]
  exact add_le_add (hy.sqGap_le hz) (hz.sqGap_le hy)

lemma mono (hy : RestrictSlot s σ y r) (hz : RestrictSlot s σ z u) (h : y ≤ z) : r ≤ u := by
  replace h := (hy.gap_le hz).trans
    (mul_nonpos_of_nonneg_of_nonpos B.dim_pos.le (gap_nonpos.mpr h))
  exact gap_nonpos.mp (nonpos_of_mul_nonpos_right h A.dim_pos)

lemma unique (hy : RestrictSlot s σ y r) (hz : RestrictSlot s σ y u) : r = u :=
  (hy.mono hz le_rfl).antisymm (hz.mono hy le_rfl)

lemma shift_pair (hy : RestrictSlot s σ y r) (t : ℝ) :
    RestrictSlot s σ (shift y t) (shift r t) := by
  intro x
  have e := congrArg (fun w => shift w t) (hy (shift x (-t)))
  rw [shift_inf, ← act_shift, ← sum_shift, ← sum_shift, shift_inf, shift_shift,
    neg_add_cancel, shift_zero] at e
  exact e

lemma dist_le (hy : RestrictSlot s σ y r) (hz : RestrictSlot s σ z u) :
    dist r u ≤ Real.sqrt (B.dim / A.dim) * dist y z := by
  have h := Real.sqrt_le_sqrt ((le_div_iff₀' A.dim_pos).mpr (hy.dist_sq_le hz))
  rwa [← div_mul_eq_mul_div, Real.sqrt_mul (div_pos B.dim_pos A.dim_pos).le,
    Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at h

lemma exists_all (h : Dense {y : S B | ∃ r, RestrictSlot s σ y r}) (y : S B) :
    ∃ r, RestrictSlot s σ y r := by
  obtain ⟨v, hv, t⟩ := mem_closure_iff_seq_limit.mp (h y)
  change ∀ n, ∃ r, RestrictSlot s σ (v n) r at hv
  choose r hr using hv
  have hc : CauchySeq r := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    have hp := Real.sqrt_pos.mpr (div_pos B.dim_pos A.dim_pos)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp t.cauchySeq _ (div_pos hε hp)
    exact ⟨N, fun n hn => ((hr n).dist_le (hr N)).trans_lt ((lt_div_iff₀' hp).mp (hN n hn))⟩
  obtain ⟨r', t'⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨r', fun x => ?_⟩
  have tx := tendsto_const_nhds (x := x) (f := Filter.atTop (α := ℕ))
  let := BTMetric.topologicalLattice (S A)
  let := BTMetric.topologicalLattice (S s.sum)
  have ts := ((S.continuous_sum s).tendsto _).comp (tx.prodMk_nhds t)
  refine tendsto_nhds_unique (((S.continuous_sum s).tendsto _).comp
    ((tx.inf_nhds t').prodMk_nhds t)) ?_
  exact (ts.inf_nhds (((S.continuous_act σ).tendsto _).comp ts)).congr
    (fun n => (hr n x).symm)

lemma lipschitz {f : S B → S A} (h : ∀ y, RestrictSlot s σ y (f y)) :
    LipschitzWith ⟨_, Real.sqrt_nonneg (B.dim / A.dim)⟩ f :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y => (h x).dist_le (h y)

lemma fix (hy : RestrictSlot s σ y r) :
    S.act σ (S.sum s r y) = S.sum s r y := by
  symm
  exact eq_of_le_of_rk_ge
    (inf_eq_left.mp ((hy r).symm.trans (by rw [inf_idem])))
    (S.rk_act ..).le

section Passive

variable {D : Row C} (w : S D)

def passive (σ : s.sum.Iso s.sum) (D : Row C) :
    (s.mul (.refl D)).sum.Iso (s.mul (.refl D)).sum :=
  (.trans (.symm (.sumMul s D)) (.trans (σ.mul (.refl D)) (.sumMul s D)))

lemma slot_mul (hy : RestrictSlot s σ y r) (x : S A) :
    S.sum (s.mul .rfl) (S.mul (x ⊓ r) w) (S.mul y w) =
      S.sum (s.mul .rfl) (S.mul x w) (S.mul y w) ⊓
      S.act (passive σ D) (S.sum (s.mul .rfl) (S.mul x w) (S.mul y w)) := by
  rw [passive, ← act_sumMul, ← act_sumMul, act_trans, act_symm_act,
    act_trans, act_mul, act_refl, ← act_inf, ← mul_inf_left, hy]

lemma fix_mul (hy : RestrictSlot s σ y r) :
    S.act (passive σ D) (S.sum (s.mul .rfl) (S.mul r w) (S.mul y w)) =
      S.sum (s.mul .rfl) (S.mul r w) (S.mul y w) := by
  rw [passive, ← act_sumMul, act_trans, act_symm_act, act_trans, act_mul, act_refl, hy.fix]

open Filter

/-- Maximality still holds with a passive factor, even compared to non-pure points. -/
lemma le_mul (hy : RestrictSlot s σ y r) {a : S (A * D)} {b : S (B * D)}
    (h : S.act (passive σ D) (S.sum (s.mul .rfl) a b) = S.sum (s.mul .rfl) a b)
    (hb : b ≤ S.mul y w) :
    a ≤ S.mul r w := by
  apply sqGap_eq_zero.mp
  refine le_antisymm ?_ (sqGap_nonneg ..)
  have ht := tendsto_sqGap_shift a (S.mul r w)
  rw [← add_zero 0]
  apply ge_of_tendsto (ht.add ht)
  filter_upwards [eventually_ge_atTop 0] with t ht
  let i := s.mul (.refl D)
  let p := S.sum i a b
  let q := S.sum i (S.mul (shift r t) w) (S.mul y w)
  have h₁ := sqGap_sup_add_sqGap_inf p (S.act (passive σ D) p) q (S.act (passive σ D) q)
  replace h₁ := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (sqGap_nonneg ..)).trans h₁) i.sum.dim_pos.le
  unfold p q at h₁
  rw [sqGap_act, h, inf_idem, ← hy.slot_mul w, inf_eq_right.mpr (le_shift _ ht),
    sqGap_sum, mul_add, sqGap_sum, shift_mul, sqGap_of_le hb, mul_zero,
    add_zero, add_zero, ← mul_add] at h₁
  exact le_of_mul_le_mul_left h₁ (A * D).dim_pos

end Passive

end RestrictSlot

end OAI.NumberTheory.Langlands.LMS
