module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step.ClimbDepth
public import OAI.NumberTheory.Langlands.PointEval
import OAI.NumberTheory.Langlands.FundamentalCurve.Point.ObsTensor

/-!
# Layer product bound and tensor depth
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step

open ArithmeticIntersections Arith
open scoped Ac
variable {R : Arith} {v : Place R} (e : v.Eval)
variable {A B C D : R.Bundle} {f : Mor A.gen B.gen} {g : Mor C.gen D.gen}
variable [EvalPointKit R]


public theorem initial (A B f) :
    layer e A B f 0 = A.obsRank B e.point f := by
  rw [Bundle.obsRank,e.point_apply,e.point_apply]
  rfl

variable [SlopeKit R]

public theorem strict_iff_point :
    e.Strict A B f ↔ A.StrictAt B e.point f := by
  have h : A.obsDefect B e.point f = 0 ↔ e.loss (A.domain B f).quot = 0 := by
    rw [Bundle.obsDefect,e.point_apply,← SlopeKit.done_iff,Place.Eval.Done,
      TraceKit.trace_of_nonpos _ _ le_rfl,ENNReal.ofReal_zero]
    exact nonpos_iff_eq_zero
  exact ⟨fun k => ⟨k.rat,h.mpr k.loss⟩,fun k => ⟨k.rat,h.mp k.eq⟩⟩

public theorem point_product (hf : e.Strict A B f) (hg : e.Strict C D g) :
    e.q (A.tensor C) (B.tensor D) (f ⊗ₐ g) 0 = e.q A B f 0 * e.q C D g 0 := by
  simp only [q_nonpos _ _ _ _ le_rfl, initial]
  exact e.point.obs_tensor ((strict_iff_point e).mp hf) ((strict_iff_point e).mp hg)

public theorem product (hf : A.Rat B f) (hg : C.Rat D g) {s t} (hs : 0 < s) (ht : 0 < t) :
    e.q A B f s * e.q C D g t ≤ e.q (A.tensor C) (B.tensor D) (f ⊗ₐ g) (s+t) := by
  refine q_product _ _ _ _ _ _ _ _ _ _ ?_ hs ht
  intro x y hx hy
  rw [layer_eq e hf hx,layer_eq e hg hy,layer_eq e (hf.tensor hg) (add_nonneg hx hy),
    initial,initial,initial]
  have p := (rat_shift v (-x)).mpr hf
  have q := (rat_shift v (-y)).mpr hg
  exact (e.point.obs_tensor_le p q).trans (e.point.obs_post_le (p.tensor q)
    (fits_tensor v B D (by ring)) (Mor.seq_aid _))


variable [Serre.Available.{0}]

omit [EvalPointKit R] in
private theorem sharp {a : ℝ} (hf : e.depth A B f = a) {t} (ht : 0 < t) :
    0 < e.q A (B.shift v (-a)) f t := by
  refine lt_of_le_of_ne (q_nonneg ..) (Ne.symm ?_)
  rw [Ne,q_zero _ ((le_depth _).mp hf.ge) ht, shift_target,hf,← EReal.coe_add,
    add_neg_cancel,EReal.coe_le_coe_iff]
  exact ht.not_ge


private theorem upper {a b : ℝ} (hf : e.depth A B f = a) (hg : e.depth C D g = b) :
    e.depth (A.tensor C) (B.tensor D) (f ⊗ₐ g) ≤ a + (b : EReal) := by
  have x := (le_depth _).mp hf.ge
  have y := (le_depth _).mp hg.ge
  have h := stensor x y
  let V := (B.tensor D).shift v (-(a+b))
  have z := post e (fits_tensor v B D (neg_add a b).symm)
    (A := A.tensor C) (Mor.seq_aid (f ⊗ₐ g))
  have k : e.depth (A.tensor C) V (f ⊗ₐ g) ≤ 0 := by
    by_contra! k
    obtain ⟨s,l,m⟩ := EReal.exists_between_coe_real k
    have hs := EReal.coe_pos.mp l
    have hp := half_pos hs
    have w := (mul_pos (sharp e hf hp) (sharp e hg hp)).trans_le (product e x.rat y.rat hp hp)
    rw [add_halves,z.2 h,(q_zero e (z.1.mp h) hs).mpr m.le] at w
    exact lt_irrefl _ w
  unfold V at k
  rw [shift_target] at k
  rw [← EReal.coe_add,← (EReal.addLECancellable_coe (-(a+b))).add_le_add_iff_right,
    ← EReal.coe_add, add_neg_cancel,EReal.coe_zero]
  exact k

private theorem depth_tensor (hf : e.depth A B f ≠ ⊥) (hg : e.depth C D g ≠ ⊥) :
    e.depth (A.tensor C) (B.tensor D) (f ⊗ₐ g) = e.depth A B f + e.depth C D g := by
  apply le_antisymm
  · by_cases a : e.depth A B f = ⊤
    · rw [a,EReal.top_add_of_ne_bot hg]; exact le_top
    by_cases b : e.depth C D g = ⊤
    · rw [b, add_comm,EReal.top_add_of_ne_bot hf]; exact le_top
    have x := EReal.coe_toReal a hf
    have y := EReal.coe_toReal b hg
    rw [← x,← y]
    exact upper e x.symm y.symm
  · apply cmp_add
    intro a b
    rw [le_depth,le_depth,le_depth]
    intro x y
    exact (post e (fits_tensor v B D (neg_add a b).symm) (Mor.seq_aid _)).1.mp (stensor x y)

public theorem spot_rules : e.SpotRules where
  toDepthRules := rules e
  depth_tensor := depth_tensor e
  q_tensor hf hg hs ht := product e hf.rat hg.rat hs ht
  q0_tensor := point_product e

public theorem spot : R.Spot := ⟨fun _ => spot_rules _⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step
