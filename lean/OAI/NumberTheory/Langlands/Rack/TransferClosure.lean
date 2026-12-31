module

public import OAI.NumberTheory.Langlands.Rack.NatTransfer
import OAI.NumberTheory.Langlands.Rack.Rates
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import Mathlib.Tactic.LinearCombination

/-!
# Proof of transfer

Last step: naturality of the output maps. The construction by
averaged optimization respects sums because prices are additive
on split states, and the cutting inequality ensures, at split
input, that split optimizers optimize even on the whole window.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Rack

open _root_.Filter Topology

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} {J : JensenTest Ω}
  {S : LMS C} {g : Gens S Ω} {A B : Row C}

private lemma sum_interp (h : A.Same B) (x : S A) (y : S B) (u v)
    {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    S.sum h (interp x u t) (interp y v t) = interp (S.sum h x y) (S.sum h u v) t := by
  have t' := sub_nonneg.mpr t1
  apply eq_interp t0 t1
  · apply le_of_sq_le_sq _ (by positivity)
    rw [← mul_le_mul_iff_right₀ h.sum.dim_pos, S.dist_sum_sq,
      dist_interp_left _ _ t0 t1, dist_interp_left _ _ t0 t1]
    linear_combination -t^2 * S.dist_sum_sq h x u y v
  · apply le_of_sq_le_sq _ (by positivity)
    rw [← mul_le_mul_iff_right₀ h.sum.dim_pos, S.dist_sum_sq,
      dist_interp_right _ _ t0 t1, dist_interp_right _ _ t0 t1]
    linear_combination -(1-t)^2 * S.dist_sum_sq h x u y v

local instance : RankCC (S A) := BTMetric.rankCC _

namespace ProperRates

variable {p : Rates S Ω} (P : ProperRates J g p)
  {x : Ω → S A} {y : Ω → S B} {a b : S A} {c d : S B}

include P

private lemma best_split_le (h : A.Same B) (bx : HasBound x) (by' : HasBound y)
    (ab : a ≤ b) (cd : c ≤ d) (t : ℝ) :
    S.sum h (best a b (p x) t) (best c d (p y) t) ≤
      best (S.sum h a c) (S.sum h b d) (p (fun s ↦ S.sum h (x s) (y s))) t := by
  have X := (P.price bx).best_spec ab t
  have Y := (P.price by').best_spec cd t
  have Z := (P.price (bx.lmsSum h by')).best_spec (S.sum_mono h ab cd) t
  let i := best a b (p x) t
  let j := best c d (p y) t
  refine Z.greatest (S.sum h i j)
    ⟨S.sum_mono _ X.mem.1 Y.mem.1, S.sum_mono _ X.mem.2 Y.mem.2⟩ ?_
  obtain ⟨u,hu,v,hv,k⟩ := Cut.exists_window Z.mem.1 Z.mem.2
  have xg := mul_le_mul_of_nonneg_left (X.le u hu) A.dim_pos.le
  have yg := mul_le_mul_of_nonneg_left (Y.le v hv) B.dim_pos.le
  apply (mul_le_mul_iff_right₀ h.sum.dim_pos).mp
  unfold gain at xg yg ⊢
  linear_combination xg + yg + P.cut bx by' k + P.sum h bx by' i j +
    t * k.rank - t * S.rk_sum h i j

private lemma shelf_sum (h : A.Same B) (bx : HasBound x) (by' : HasBound y)
    (ab : a ≤ b) (cd : c ≤ d) :
    S.sum h (shelf a b (p x)) (shelf c d (p y)) =
      shelf (S.sum h a c) (S.sum h b d) (p (fun s ↦ S.sum h (x s) (y s))) := by
  have X := P.price bx
  have Y := P.price by'
  have Z := P.price (bx.lmsSum h by')
  have i := X.best_mono ab
  have j := Y.best_mono cd
  have e := S.sum_mono h ab cd
  apply eq_of_le_of_rk_ge
  · have m : Monotone (fun t ↦ S.sum h (best a b (p x) t) (best c d (p y) t)) :=
      fun _ _ l ↦ S.sum_mono h (i l) (j l)
    exact (map_average₂ (S.sum h) (S.continuous_sum _)
      (fun _ _ _ _ ↦ sum_interp h _ _ _ _ (by norm_num) (by norm_num))
      i j m (fun _ ↦ rfl)).trans_le (average_mono m (Z.best_mono e)
        (fun t _ ↦ P.best_split_le h bx by' ab cd t))
  · rw [← mul_le_mul_iff_right₀ h.sum.dim_pos, S.rk_sum, Z.rank_shelf e,
      X.rank_shelf ab,Y.rank_shelf cd]
    linear_combination S.rk_sum h b d + P.sum h bx by' a c - P.sum h bx by' b d

variable (j : Joint J S g) (r : InvariantRates J p)
include j r

private lemma output_sum (h : A.Same B) (bx : HasBound x) (by' : HasBound y) :
    Kernel.output p (fun s ↦ S.sum h (x s) (y s)) =
      S.sum h (Kernel.output p x) (Kernel.output p y) := by
  refine tendsto_nhds_unique ((P.kernel j r _).limit (bx.lmsSum h by'))
    ((((S.continuous_sum h).tendsto _).comp (((P.kernel j r _).limit bx).prodMk_nhds
      ((P.kernel j r _).limit by'))).congr' (eventually_bounds.mono fun t ht ↦ ?_))
  simpa only [Function.comp_apply,S.sum_shift,S.sum_zero_zero] using
    P.shelf_sum h bx by' (shift_mono_right 0 ht) (shift_mono_right 0 ht)

private lemma output_act (e : A.Iso B) (bx : HasBound x) :
    Kernel.output p (fun s ↦ S.act e (x s)) =
      S.act e (Kernel.output p x) := by
  refine tendsto_nhds_unique ((P.kernel j r _).limit (bx.act e))
    ((((S.continuous_act e).tendsto _).comp ((P.kernel j r _).limit bx)).congr'
      (eventually_bounds.mono fun t ht ↦ ?_))
  simpa only [Function.comp_apply,S.act_shift,S.act_zero] using map_shelf (P.price bx) (P.price (bx.act e))
    (shift_mono_right 0 ht) (S.act e) (S.act_surjective e) (S.isometry_act e)
    (fun _ _ ↦ S.act_le_act _) (k := 0) (by simp) (P.act e bx)

end ProperRates

private lemma exists_sends (j : Joint J S g) : ∃ T : NatTransfer J S, T.Sends g := by
  obtain ⟨p,P,r⟩ := ProperRates.exists_invariant j
  exact ⟨{
    map := fun A ↦ (P.kernel j r A).transfer
    sum := fun h _ _ bx by' ↦ P.output_sum j r h bx by'
    act := fun e _ bx ↦ P.output_act j r e bx },
    fun _ _ hx ↦ (P.kernel j r _).sends (j.bounded_word hx) (P.prescribed j hx)⟩

public theorem natTransferWorks : NatTransferWorks :=
  ⟨exists_sends⟩

public theorem transferWorks : TransferWorks :=
  ⟨fun j A ↦ (exists_sends j).elim (fun T h ↦ ⟨T.map A,fun _ hx ↦ h hx⟩)⟩

end OAI.NumberTheory.Langlands.Rack
