module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Falls
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Canyons
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Corner
public import OAI.NumberTheory.RankCircuits.XL.North.Current
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

namespace Model
open Auto.GL2

variable {q : Primes} {M : Type} [AddCommGroup M] [DistribMulAction GA M]
  [DistribMulAction GQ M]
variable (a : Model q M)
variable {x : M}

open Finset

variable (q) in
def Low (x : M) : Prop :=
  ∀ k, downstream q (hereK q k • x) = 0

variable (q M) in
def low : AddSubgroup M where
  carrier := {x | Low q x}
  zero_mem' := by intro k; simp [downstream, swell, echoTame]
  add_mem' := by
    intro x y hx hy k
    convert add_eq_zero_iff_eq_neg.mpr (show downstream q (hereK q k • x) =
      -downstream q (hereK q k • y) by rw [hx k, hy k, neg_zero]) using 1
    simp [downstream, swell, echoTame, sum_add_distrib]
  neg_mem' := by
    intro x hx k
    convert show -(downstream q (hereK q k • x)) = 0 from by rw [hx k, neg_zero] using 1
    simp [downstream, swell, echoTame]

lemma Low.shift (h : Low q x) (k) : Low q (hereK q k • x) := by
  intro g
  rw [← mul_smul, ← map_mul, h]

lemma Low.nsmul (h : Low q x) (n : ℕ) : Low q (n • x) := (low q M).nsmul_mem h n

section
variable [SMulCommClass GA GQ M]

lemma downstream_pow (y : M) (i : ℕ) :
    downstream q (loc q (tau q) ^ i • y) = loc q (tau q) ^ i • downstream q y := by
  let f := loc q (tau q)
  have e : swell q (f ^ i • y) = f ^ i • swell q y := by
    simp only [swell, smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  unfold downstream echoTame
  rw [e, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← smul_comm (hereK q _) (_ ^ i), ← mul_smul, ← mul_smul,
      (Commute.pow_pow_self f j i).eq]

lemma Low.pow (h : Low q x) (i : ℕ) : Low q (loc q (tau q) ^ i • x) := by
  intro k
  rw [smul_comm, downstream_pow, h, smul_zero]

lemma Low.echo (h : Low q x) (t) (n) : Low q (echoTame q t n x) :=
  (low q M).sum_mem fun _ _ => (h.pow _).shift _

end

lemma double_echo (n : ℕ) (x : M) :
    echoTame q (mirror q (tau q)) n x = ∑ i ∈ range n, double q (tau q ^ i) x := by
  simp only [echoTame, double, mirror, map_pow]

lemma r_swell (x : M) :
    a.r (swell q x) = q.val • a.r x := by
  simp only [swell, map_sum, ← hereG_kin, kin_upper, a.r_upper, sum_const, card_univ, ZMod.card]

lemma r_downstream (x : M) :
    a.r (downstream q x) = ((q.val ^ 2 - 1) * q.val) • a.r x := by
  simp only [downstream, double_echo, map_sum,
    a.r_double _ _ ((inertia q).pow_mem (tau_mem q) _),
    sum_const, card_range, a.r_swell, mul_smul]

lemma rise (h : Low q x) (hc : x ∈ a.C) :
    ((q.val ^ 2 - 1) * q.val) • x ∈ a.J := by
  refine a.modal hc ?_
  intro k
  rw [sample, hereG_kin, ← a.r_downstream, h, map_zero]

lemma d_downstream (hj : x ∈ a.J) :
    a.d (downstream q x) = (q.val ^ 2 - 1) • a.d (swell q x) := by
  have hy : swell q x ∈ a.J := a.J.sum_mem fun _ _ => a.j_shift hj _
  simp only [downstream, double_echo, map_sum,
    a.d_double _ hy _ ((inertia q).pow_mem (tau_mem q) _),
    sum_const, card_range]

lemma vanish (h : Low q x) (hx : Stable q (ball q 1) x) (hj : x ∈ a.J) :
    ((q.val ^ 2 - 1) * (q.val + 1)) • x = 0 := by
  refine a.null hj ((a.arc hj).principal (sample_stable _ hx) _ ?_)
  intro k
  have e : (q.val ^ 2 - 1) • a.d (swell q (hereK q k • x)) = 0 := by
    rw [← a.d_downstream (a.j_shift hj _), h, map_zero]
  simpa only [sample, map_mul, mul_smul, swell, map_sum, ← hereG_kin, kin_upper,
    PadicInt.coe_natCast] using e

def crack (q : Primes) := ((q.val ^ 2 - 1) * (q.val + 1)) * ((q.val ^ 2 - 1) * q.val)

lemma crack_pos (q : Primes) : 0 < crack q := by
  have : 0 < q.val := q.property.pos
  have m : 0 < q.val ^ 2 - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ q.property.one_lt (by decide))
  exact Nat.mul_pos (Nat.mul_pos m (Nat.succ_pos _)) (Nat.mul_pos m this)

variable [SMulCommClass GA GQ M]

lemma dl (hx : Stable q (ball q 1) x) (h : Low q x) :
    crack q • echoTame q a.band (q.val + 1) x = 0 := by
  rw [crack, mul_smul]
  have hy := h.echo a.band (q.val + 1)
  refine a.vanish (hy.nsmul _) (Stable.smul ?_ _) (a.rise hy (a.torus x hx))
  exact Stable.sum fun _ _ => stable_k (hx.smul _) _
