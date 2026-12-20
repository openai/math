module

public import OAI.NumberTheory.ShaFiniteness.Cross.Sweep
import OAI.NumberTheory.ShaFiniteness.Cross.Rebate

/-!
# Budget for a sweep

At each step:

* rebate for the defect in hitting the mask increment;
* rebate for the shortfall of the specialized output cut (from digit projection)
  against the trace of the generic output.

By the penalty count in `Scan.penalty_le`, these two suffice.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Cross.Sweep
open OAI.NumberTheory.HeckeWeil.AR WC Stage Stage.Obj Function

variable {V : Type} {wt : V → ℝ} {W : WC wt} {n : ℕ}
    {S : W.Face} {D : W.Bundle} {B : Fin (n+1) → W.Bundle}
    (A : Sweep S D B)

variable [W.Sound]

private theorem price_insert (i : Fin n) (X) :
    (B i.castSucc).price ((A.insert i).map X) = (B i.succ).price X := by
  have h := (A.integral_insert i).map_eq_of_mass (A.inj i)
    ((A.neutral i.castSucc).le _ |>.trans_eq (A.neutral i.succ).top.symm) X
  rw [Bundle.price, Bundle.price, h]

noncomputable section

variable (m : Fin (n+1) → S.obj.Cut)

private def shortfall (v : V) {d : ℝ} (hd : 0 ≤ d) (i : Fin n) :=
  gap (D.trace v d (A.output m i)) ((A.bar v hd).output (S.trace v d ∘ m) i)

private def miss (v : V) {d : ℝ} (hd : 0 ≤ d) :=
  (A.bar v hd).defect (S.trace v d ∘ m)

private def costPre (j k : Fin (n+1)) :=
  (B j).price ((A.ev j).comap (m k))

namespace Schedule
variable {A m} {M} (h : A.Schedule M m)
include h
variable (s : Finset V) {d : ℝ} (hd : 0 ≤ d)

private theorem shortfall_step (i : Fin n) :
    A.costPre m i.castSucc i.succ + ∑ v ∈ s, wt v * A.shortfall m v hd i ≤
      A.costPre m i.succ i.succ + D.price (A.output m i) := by
  have p := (A.integral_digit i).rebate_shortfall
    (h.good_pre i.castSucc i.succ) D.good_bot s d
    (P := fun v => (A.bar v hd).output (S.trace v d ∘ m) i)
    (fun v => by
      rw [D.trace_bot, sup_bot_eq]
      exact ((A.bar v hd).digit i).map_mono ((A.integral_ev _).trace_pre_le ..))
  rw [D.price_bot, add_zero, sup_bot_eq, Hom.comap_bot, A.ker_inf,
    h.stable _ i, A.price_insert] at p
  exact p

private theorem miss_step (i : Fin n) :
    A.costPre m i.castSucc i.castSucc + (A.slot i.castSucc).price (m i.succ) +
        ∑ v ∈ s, wt v * A.miss m v hd i ≤
      A.costPre m i.castSucc i.succ + (A.slot i.castSucc).price (m i.castSucc) := by
  let P (v) :=
    let e := (A.bar v hd).ev i.castSucc
    e.map (e.comap (S.trace v d (m i.castSucc))) ⊔ S.trace v d (m i.succ)
  have p := (A.integral_ev i.castSucc).rebate_shortfall
    (h.good_pre i.castSucc i.castSucc) (h.good i.castSucc i.succ) s d
    (P := P) (fun v => sup_le_sup
      (((A.bar v hd).ev i.castSucc).map_mono ((A.integral_ev _).trace_pre_le ..)) le_rfl)
  have le : (A.ev i.castSucc).comap (m i.succ) ≤ (A.ev i.castSucc).comap (m i.castSucc) :=
    (A.ev i.castSucc).comap_mono (h.anti Fin.castSucc_lt_succ.le)
  rw [h.hit, inf_eq_right.mpr le] at p
  exact p

private theorem step (i : Fin n) :
    -D.price (A.output m i) + ∑ v ∈ s, wt v * (A.shortfall m v hd i + A.miss m v hd i) ≤
      ((A.slot i.castSucc).price (m i.castSucc) - (A.slot i.castSucc).price (m i.succ)) -
        (A.costPre m i.castSucc i.castSucc - A.costPre m i.succ i.succ) := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  linarith only [h.shortfall_step s hd i, h.miss_step s hd i]

private theorem charge_half (v : V)
    (hs : ∀ j, (A.bar v hd).Stable (S.trace v d (m j))) :
    A.charge M m v hd / 2 ≤ ∑ i, (A.shortfall m v hd i + A.miss m v hd i) := by
  let z := S.trace v d ∘ m
  have hanti : Antitone z := ((A.slot 0).trace_mono v d).comp_antitone h.anti
  have h0 : z 0 = ⊤ := by unfold z; rw [comp_apply, h.zero]; exact (A.slot 0).trace_top v d
  have hl : z (Fin.last _) = S.trace v d M := by unfold z; rw [comp_apply, h.last]
  rw [charge, ← hl, Finset.sum_add_distrib]
  exact (A.bar v hd).penalty_le hanti hs h0 _ (by rw [hl]; exact h.sum_len_trace v hd)

theorem budget (hs : ∀ v ∈ s, ∀ j, (A.bar v hd).Stable (S.trace v d (m j))) :
    (∑ i, -D.price (A.output m i)) + ∑ v ∈ s, wt v * (A.charge M m v hd / 2) ≤ A.balance m := by
  have hz : A.costPre m 0 0 = 0 := by
    rw [costPre, h.zero, Hom.comap_top]
    exact (A.neutral 0).mass
  have hl : A.costPre m (.last _) (.last _) ≤ 0 := by
    rw [costPre, ← WithBot.coe_le_coe, WithBot.coe_zero, ← (h.good_pre _ _).price]
    exact (A.neutral _).le _
  refine (add_le_add le_rfl (Finset.sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (h.charge_half hd v (hs v hv)) (W.pos v).le)).trans ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun i _ => h.step s hd i).trans ?_
  rw [Finset.sum_sub_distrib, sum_steps (fun j => A.costPre m j j), hz]
  exact sub_le_self _ (sub_nonneg.mpr hl)

end Schedule
end
end OAI.NumberTheory.ShaFiniteness.Cross.Sweep
