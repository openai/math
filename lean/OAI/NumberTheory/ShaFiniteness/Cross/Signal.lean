module

public import OAI.NumberTheory.ShaFiniteness.Cross.Dose
public import OAI.NumberTheory.ShaFiniteness.Cross.Readout
import OAI.NumberTheory.ShaFiniteness.Flags.Layered

/-!
# Signal bound from indicator test
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.FS.Dose
open OAI.NumberTheory.HeckeWeil.AR
variable {D : Script} [TapeTheory] [FlagTheory.{1}] {S : FS D} [BasicPriceTheory]
    {p q : Nat.Primes} (R : S.Dose p) (s : S.menu) {d : ℝ}

theorem signal_of_indic (hd : 0 ≤ d) (M : (S.slot s).obj.Cut) (x : F (S.V d).obj.Cut)
    (ht : len x = d * (len R.price - (s.val.width - len M)))
    (h : ∀ Z, S.Cheap Z →
      d * (S.tape.deg R.hist Z - gap (S.realize s Z) M) ≤ pair x (indic (S.readout q d Z)))
    {A : S.State} (hA : Lives S.cheapLattice A) (ha : len A = 0) :
    d * ((∑ v, v.weight * pair (R.Q v) A) + pair (indic M) (pushF (S.realize s) A)) ≤
      pair x (pushF (S.readout q d) A) := by
  have hl : Layered (fun A : S.State =>
      d * ((∑ v, v.weight * pair (R.Q v) A) + pair (indic M) (push (S.realize s) A) -
        s.val.width * len A)) :=
    (((Layered.sum fun v _ => (Layered.pair_right (R.Q v)).const_mul v.weight).add
      ((Layered.pair_right _).comp_push (S.embed_realize s).toPush)).sub
        (Layered.len.const_mul _)).const_mul d
  have hr : Layered (fun A : S.State => pair x (push (S.readout q d) A)) :=
    (Layered.pair_right _).comp_push (S.grade_readout q hd).toPush
  rw [← sub_zero ((∑ v, _) + _), ← mul_zero s.val.width, ← ha]
  refine hl.le hr ?_ A ?_
  · rw [ind_top, (S.embed_realize s).toPush.push_anchor,
      (S.grade_readout q hd).toPush.push_anchor]
    simp only [pair_anchor, one_mul, len_anchor, S.rate_state, indic, len_ind, ht, R.len_price]
    ring
  · intro t
    rw [(S.embed_realize s).toPush.push_ind, (S.grade_readout q hd).toPush.push_ind,
      len_ind, indic, pair_ind]
    have hc := S.mem_cheapLattice.mp (hA t)
    refine (mul_le_mul_of_nonneg_left ?_ hd).trans (h _ hc)
    rw [inf_comm M, gap, (S.embed_realize s).len_eq, sub_sub_eq_add_sub]
    exact sub_le_sub (add_le_add (S.pair_le_deg_charge R.active R.supports R.hi hc) le_rfl) le_rfl

end OAI.NumberTheory.ShaFiniteness.FS.Dose
