module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.Degree.OptInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Lower and upper intervals of the scalar kernel

Work with a generic short exact sequence A → T → B; A will be a
broad emitter slot, T the neutral tape and B the coda. On reversal,
T has the subbundle B. Optimizing in T over the upper interval
from B gives A's profit with an affine correction; optimizing over
the lower interval up to B (capacity) gives B's profit with another.
All these formulas here refer to the primal, non-emitter-side kernel.

-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} [Coherent R]
  (A T B : R.Bundle) (r : Reversal R S)

/-- Capacity of a subbundle is its own profit. -/
private lemma capacity_range {i : Mor A.obj T.obj} (hi : i.SatMono) (v : ℝ) :
    T.degree.capacity (A.map T i).range v = A.degree.profit (-v) := by
  let f := A.map T i
  have hr (u : A.Cut) : rk (f.push u) = rk u :=
    (len R.G).sb_push_monic ((A.monic_map_iff ..).mpr hi.monic) u
  have eq (u : A.Cut) : T.degree.reward v (f.push u) = A.degree.reward v u := by
    rw [Degree.reward, Bundle.degree_apply, A.d_push T hi, hr]
    rfl
  rw [← Degree.capacity_top, ← EReal.coe_eq_coe_iff]
  apply le_antisymm
  · rw [Degree.coe_capacity]
    refine iSup₂_le fun x hx => ?_
    have he := eq (f.pull x)
    rw [Mor.push_pull, inf_eq_left.mpr hx] at he
    rw [he]
    exact A.degree.reward_le_capacity v le_top
  · rw [Degree.coe_capacity A.degree]
    refine iSup₂_le fun u _ => ?_
    rw [← eq]
    exact T.degree.reward_le_capacity v (by simpa using f.push_mono (show u ≤ ⊤ from le_top))

variable [Coherent S]

private lemma rev_upper (x : A.Cut) (t : ℝ) :
    (r.bundle A).degree.optVal (r.cut x) ⊤ t =
      (A.degree.capacity x (-t) + (t * A.rank - A.deg) : ℝ) := by
  have eq (u : A.Cut) :
      (r.bundle A).degree.reward t (r.cut u) =
      A.degree.reward (-t) u + ↑(t * A.rank - A.deg) := by
    have hr : rk (r.cut u) = A.rank - rk u := r.rank_cut u
    rw [Degree.reward, Degree.reward, Bundle.degree_apply, Bundle.degree_apply, hr, r.d_cut]
    simp only [sub_eq_add_neg, ← EReal.coe_neg, add_assoc, ← EReal.coe_add]
    congr 2
    ring
  rw [EReal.coe_add]
  apply le_antisymm
  · refine iSup₂_le fun y hy => ?_
    obtain ⟨u,rfl⟩ := r.cut_surjective y
    rw [eq]
    exact add_le_add (A.degree.reward_le_capacity _ (r.cut_le_cut.mp hy.1)) le_rfl
  · apply EReal.add_le_of_le_sub
    rw [Degree.coe_capacity]
    refine iSup₂_le fun u hu => ?_
    apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr
    rw [← eq]
    exact (r.bundle A).degree.reward_le_optVal ⟨r.cut_le_cut.mpr hu, le_top⟩ _

private lemma rev_profit (t : ℝ) :
    (r.bundle A).degree.profit (-t) = A.degree.profit t + (t * A.rank - A.deg) := by
  simpa only [r.cut_top, Degree.optVal_bot, Degree.capacity_top, neg_neg,
    EReal.coe_eq_coe_iff] using rev_upper A r ⊤ t

lemma upper {i : Mor A.obj T.obj} (hi : i.SatMono) (t : ℝ) :
    (r.bundle T).degree.optVal
      ((r.bundle T).map (r.bundle A) (r.map A T i)).ker ⊤ t =
      ↑(A.degree.profit t + (t * T.rank - T.deg)) := by
  rw [r.map_map, ← r.cut_range, rev_upper, capacity_range A T hi, neg_neg]

lemma lower {i : Mor A.obj T.obj} {p : Mor T.obj B.obj} (h : ShortExactA i p) (t : ℝ) :
    (r.bundle T).degree.capacity
      ((r.bundle T).map (r.bundle A) (r.map A T i)).ker t =
      B.degree.profit t + (t * B.rank - B.deg) := by
  have k := (r.short_map A T B i p).mpr h
  have ks : Bundle.SES (r.bundle B) (r.bundle T) (r.bundle A)
      ((r.bundle B).map (r.bundle T) (r.map T B p))
      ((r.bundle T).map (r.bundle A) (r.map A T i)) := ⟨_,_,rfl,rfl,k⟩
  rw [← ks.short.exact.range, capacity_range, rev_profit]
  exact (r.bundle B).satMono_of_short _ _ k

open Filter

/-- Remove the affine corrections in a scaling identity by testing at infinity. -/
lemma remove_affine {c k r₁ r₂ d₁ d₂ : ℝ} (hc : 0 < c) (hr : c * r₂ = k * r₁)
    (h : ∀ t, B.degree.profit (c * t) + ((c * t) * r₂ - d₂) =
      k * (A.degree.profit t + (t * r₁ - d₁))) :
    d₂ = k * d₁ ∧ ∀ t, B.tiltSup [] (c * t) = (k : EReal) * A.tiltSup [] t := by
  have e (t) : B.degree.profit (c * t) + k * d₁ = k * A.degree.profit t + d₂ := by
    specialize h t
    rw [mul_add, mul_sub, mul_comm c t, mul_assoc, hr] at h
    rw [mul_comm c t]
    linarith
  have lim : Tendsto (fun t => B.degree.profit (c * t)) atTop (nhds 0) :=
    B.degree.tendsto_profit_atTop.comp (tendsto_id.const_mul_atTop hc)
  have eq := tendsto_nhds_unique ((A.degree.tendsto_profit_atTop.const_mul k).add_const d₂)
    ((lim.add_const (k*d₁)).congr e)
  simp only [mul_zero, zero_add] at eq
  refine ⟨eq, fun t => ?_⟩
  have h' : B.degree.profit (c * t) = k * A.degree.profit t := by
    apply add_right_cancel (b := k*d₁)
    rw [e, ← eq]
  rw [Bundle.tiltSup_nil, Bundle.tiltSup_nil, Bundle.dPlus_eq_profit,
    Bundle.dPlus_eq_profit, h', EReal.coe_mul]

end OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof
