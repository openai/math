module

public import OAI.NumberTheory.ShaFiniteness.Fee.ProbeBite
public import OAI.NumberTheory.ShaFiniteness.Cross.Dose
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsPush

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.FS

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

variable {D : Script} [TapeTheory] {S : FS D} {s : S.menu} {X : (S.slot s).obj.Cut}

lemma Valid.paid_mask_le {B : S.tape.Hist}
    (h : S.Valid B) (hx : S.Mask s X) :
    S.paid S.view B s X ≤
      (B.map fun m => m.cost * s.val.rate * gap X (S.view s m.X)).sum := by
  induction B with
  | nil => simp
  | cons m B ih =>
    rw [S.paid_cons, add_comm, List.map_cons, List.sum_cons]
    exact add_le_add
      (h.tail.current.bite_le s h.fine.head.good hx.split hx.cal
        (fun u => (hx.inf (S.mask_guard s h.fine.head u)).cal)) (ih h.tail)

variable [FlagTheory.{1}] {p : Nat.Primes} (R : S.Dose p)

omit [TapeTheory] [FlagTheory] in
private lemma pair_gap {Y : Type*} [Flags Y] [CutTheory Y] [ScoreTheory Y]
    {g : Levels} {x : Y} (h : g.Supports x) (k : g.hi = 0) (a : Obj Y) :
    -pair x (ind a) = ∑ i, g.jump i * gap a (cut x (g i.succ)) := by
  rw [h.pair_ind_eq]
  simp only [gap, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, g.sum_jump, k, inf_comm a]
  ring

lemma Dose.paid_bound (hx : S.Mask s X) :
    S.paid S.view R.hist s X ≤ s.val.rate *
      ∑ v, v.weight * -pair (push (S.realize s) (R.Q v)) (indic X) := by
  refine (R.valid.paid_mask_le hx).trans_eq ?_
  rw [Dose.hist, S.charges_eq, Levels.sum_rounds, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have p := (S.embed_realize s).toPush
  rw [indic, pair_gap ((R.supports v).push p) R.hi, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [p.cut_push]
  exact show (v.weight * R.g.jump i) * _ * _ = _ from by
    rw [mul_comm _ s.val.rate, mul_assoc, mul_assoc]
    rfl

end OAI.NumberTheory.ShaFiniteness.FS
