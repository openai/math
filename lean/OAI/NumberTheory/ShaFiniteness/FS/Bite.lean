module

public import OAI.NumberTheory.ShaFiniteness.Tape.LossAPI

public import OAI.NumberTheory.ShaFiniteness.FS.Paid

/-!
# Local loss estimate

Bite at a step is controlled by the gap with the protected cut,
provided split and calibrated, including the local intersections.
The whole-object formula is exact.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]
namespace Square

variable (S : Square D)
  (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
  (B : S.tape.Hist) (s : S.menu)

variable {S view B} {Good : S.tape.Cut → Prop} {m : Move D.K S.tape.Cut}

theorem Core.sum_gap_guard (H : S.Core Good view) (hm : Good m.X) {X}
    (hx : (S.slot s).Split X) (c : ℝ) :
    ∑ u ∈ D.fiber m.v.1, D.wt u * (c * gap X (S.guard view s m u)) =
      m.v.2.weight * (c * gap X (view s m.X)) := by
  rw [hx.gap (H.split s hm)]
  simp only [hx.gap (H.split_guard s hm _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [D.sum_fiber, ← D.sum_here σ]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [S.branch_guard]
  split
  · rfl
  · rw [gap_eq_zero.mpr ((S.slot s).branch_mono σ le_top), mul_zero]

namespace Current
variable (H : S.Current Good view B)
include H


theorem bite_le (hm : Good m.X) {X} (hx : (S.slot s).Split X)
    (hc : (S.slot s).Cal X)
    (hi : ∀ u, (S.slot s).Cal (X ⊓ S.guard view s m u)) :
    S.bite view B s m X ≤ m.cost * s.val.rate * gap X (view s m.X) := by
  rw [Move.cost,mul_assoc _ m.d,mul_assoc m.v.2.weight,
    ← H.core.sum_gap_guard s hm hx,S.bite_eq]
  refine Finset.sum_le_sum (fun u hu =>
    mul_le_mul_of_nonneg_left ?_ (D.wt_pos u).le)
  rw [S.bases_cons,ite_eq_left ((D.mem_fiber _ _).mp hu)]
  refine (Sub.idx_part_le ((S.slot s).red_mono u (inf_le_right (a:=X)))
    ((S.slot s).red_mono u inf_le_left) (H.shift_pos s u m.nonneg)).trans_eq ?_
  rw [(S.slot s).idx_shift u hc.stable, (S.slot s).idx_shift u (hi u).stable,
    hc.eq,(hi u).eq,gap]
  ring

theorem bite_zero {X} (hle : X ≤ view s m.X) :
    S.bite view B s m X = 0 := by
  rw [S.bite_eq]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [S.bases_cons,ite_eq_left ((D.mem_fiber _ _).mp hu),
    Sub.idx_part_zero ((S.slot s).red_mono u (hle.trans (S.view_le_guard ..)))
      (H.shift_pos s u m.nonneg),mul_zero]


theorem bite_top (hm : Good m.X) :
    S.bite view B s m ⊤ = m.cost * s.val.nu * (1 - len m.X) := by
  have e : S.bite view B s m ⊤ = m.cost * s.val.rate * gap ⊤ (view s m.X) := by
    rw [Move.cost,mul_assoc _ m.d,mul_assoc m.v.2.weight,
      ← H.core.sum_gap_guard s hm (S.slot s).split_top,S.bite_eq]
    refine Finset.sum_congr rfl (fun u hu => congrArg (D.wt u * ·) ?_)
    rw [S.bases_cons,ite_eq_left ((D.mem_fiber _ _).mp hu),
      Sub.idx_part ((S.slot s).red_mono u le_top) (H.shift_pos s u m.nonneg),
      (S.slot s).idx_shift u (S.slot s).stable_top,
      (S.slot s).idx_shift u (H.core.cal_guard s hm u).stable,
      (S.slot s).calibrated.eq,(H.core.cal_guard s hm u).eq,gap,top_inf_eq]
    ring
  rw [e,gap,top_inf_eq,H.core.len_view s hm,← s.val.rate_mul]
  change _ * ((S.slot s).obj.vol - _) = _
  rw [S.slot_vol]
  ring


theorem paid_top :
    S.paid view B s ⊤ = -(s.val.nu * S.tape.deg B ⊤) := by
  induction B with
  | nil => simp
  | cons m B ih =>
    rw [paid_cons,ih H.tail,H.tail.bite_top s H.good.head,S.tape.deg_cons_top H.adm.head]
    ring

theorem mass_charged (w) :
    (S.chargedWith view B s w).mass =
      ((S.slot s).can w).mass + s.val.nu * S.tape.deg B ⊤ := by
  unfold Bundle.mass
  rw [S.price_paid view B s w (S.slot s).good_top,H.paid_top,neg_add_cancel_right]

theorem mass_apart (w) :
    (S.apartWith view B s w).mass =
      ((S.slot s).sep w).mass + s.val.nu * S.tape.deg B ⊤ := by
  unfold Bundle.mass
  rw [H.price_apart s w (S.slot s).good_top,H.paid_top,neg_add_cancel_right]

end Current
end Square
end OAI.NumberTheory.ShaFiniteness
