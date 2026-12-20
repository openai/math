module

public import OAI.NumberTheory.ShaFiniteness.Cross.Ready
import OAI.NumberTheory.ShaFiniteness.Cross.Budget

/-!
# Accounting for heights and penalties

Slide balance is summed by first transporting all degrees to the critical
width. By calibration the correction terms are controlled by the moment
of mask increments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Cross.Run
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function

variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    {S : FS D} {p q : Nat.Primes} {R : S.Dose p} {s : S.menu} {d : ℝ}
    (r : Run R s q d)

variable {M : (S.slot s).obj.Cut}

private theorem split_price (h : r.Ready M) (j k) :
    (r.path.slot j).price (r.slide M k) =
      (R.can s s.val.width).price (r.slide M k) +
      (r.time j - s.val.width) * (s.val.rate * len (r.slide M k)) :=
  (S.slot s).price_width_modify (h.cal k) (h.good k) _ _ _ (S.bases_fin R.hist s)

private theorem split_balance (h : r.Ready M) :
    r.path.balance (r.slide M) =
      ((R.can s s.val.width).price (r.slide M 0) -
        (R.can s s.val.width).price (r.slide M (.last _))) +
      s.val.rate * ∑ i : Fin r.grid.n, (r.time i.castSucc - s.val.width) *
        (len (r.slide M i.castSucc) - len (r.slide M i.succ)) := by
  rw [Sweep.balance, ← sum_steps (fun j => (R.can s s.val.width).price (r.slide M j)),
      Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [r.split_price h, r.split_price h]
  ring

variable [BasicPriceTheory]

theorem balance_le (h : r.Ready M) :
    r.path.balance (r.slide M) ≤ R.cost s M + s.val.nu * d := by
  have len_q : len (R.quoteOn s) = s.val.width * len R.price :=
    (S.embed_realize s).toGrade.len_push _
  have rate_slot : rate (F (S.slot s).obj.Cut) = s.val.width :=
    (rate_F _).trans (S.slot_vol _)
  have moment := r.mask_moment s.val.width_pos r.cap_quote M
  rw [len_q, rate_slot] at moment
  rw [r.split_balance h, r.slide_zero, r.slide_last,
    (R.can s _).price_top, r.facts.top, ← s.val.rate_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left moment s.val.rate_pos.le)).trans_eq ?_
  rw [FS.Dose.cost, indic]
  ring

omit [BasicPriceTheory] in
theorem height :
    (∫ t, -(S.V d).price (cut (r.flag M) t)) / d = ∑ i, -(S.V d).price (r.output M i) := by
  let f := fun X => -(S.V d).price X
  have fb : f ⊥ = 0 := neg_eq_zero.mpr (S.V d).price_bot
  have ft : f ⊤ = 0 := neg_eq_zero.mpr (S.neutral d).mass
  rw [← spread_eq_integral ft (r.flag M), (r.data M).spread_eq fb ft,
    mul_div_cancel_left₀ _ r.pos.ne']

theorem budget (h : r.Ready M) {P} (hP : 0 ≤ P) :
    (∫ t, -(S.V d).price (cut (r.flag M) t)) / d +
      (∑ u : FinEmb D.K p, r.path.charge M (r.slide M) ⟨p,u⟩ hP) / (2 * D.g) ≤
      R.cost s M + s.val.nu * d := by
  have b := (h.ok.budget (D.fiber p) hP (by
    rintro ⟨l, u⟩ hul j
    have e : l = p := (D.mem_fiber ..).mp hul
    subst l
    exact r.stable_trace (h.cal j).stable u hP)).trans (r.balance_le h)
  rw [D.sum_fiber] at b
  rw [r.height, Finset.sum_div]
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun u _ => ?_)) b
  rw [Script.wt, div_mul_eq_div_div, div_eq_inv_mul _ D.g]

end OAI.NumberTheory.ShaFiniteness.Cross.Run
