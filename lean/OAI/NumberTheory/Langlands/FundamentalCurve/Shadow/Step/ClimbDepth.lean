module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step.ClimbVertical
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpotAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.BundleMove

/-!
# Depth rules via pole tests and attainment
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step
open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith} {v : Place R} [SlopeKit R] [Serre.Available.{0}] (e : v.Eval)
variable {A B C : R.Bundle} {f : Mor A.gen B.gen} {t : ℝ}


omit [SlopeKit R] [Serre.Available] in
public theorem depth_rat (h : e.depth A B f ≠ ⊥) : A.Rat B f := by
  obtain ⟨t,h⟩ := lt_iSup_iff.mp (show ⊥ < e.depth A B f from bot_lt_iff_ne_bot.mpr h)
  obtain ⟨h,_⟩ := lt_iSup_iff.mp h
  exact (rat_shift ..).mp (Place.Eval.Strict.rat h)

private theorem of_lt (h : t < e.depth A B f) : e.Depth A B f t := by
  obtain ⟨u,h⟩ := lt_iSup_iff.mp h
  obtain ⟨k,hu⟩ := lt_iSup_iff.mp h
  have w : (B.shift v (-u)).Integral (B.shift v (-t)) (aid B.gen) :=
    ⟨_, v.map_trans (neg_le_neg (EReal.coe_le_coe_iff.mp hu.le)) B⟩
  have p := sseq k (integral e w)
  erw [Mor.seq_aid] at p
  exact p

private theorem pole_aux (hf : A.Rat B f) (ht : 0 ≤ t) :
    e.Strict A (B.shift v t) f ↔ e.Done (A.domain B f).quot t := by
  have k : (A.shift v (-t)).Rat B f := by
    rw [← Mor.aid_seq f]; exact (rat_out A v (-t)).seq hf
  have p := source_swap (f := f) e (-t)
  rw [neg_neg] at p
  rw [← p,done_iff_core e ht, ← source_core e hf ht]
  exact ⟨fun h => h.loss, fun h => ⟨k,h⟩⟩

private theorem lim_aux (hf : A.Rat B f) (h : ∀ t : ℝ, 0 < t → e.Strict A (B.shift v t) f) :
    e.Strict A B f := by
  apply (post e (fits_zero v B) (Mor.seq_aid f)).1.mp
  rw [pole_aux e hf le_rfl,SlopeKit.done_iff]
  apply tendsto_nhds_unique_of_eventuallyEq (SlopeKit.slope_right ..) tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (SlopeKit.done_iff ..).mp ((pole_aux e hf (le_of_lt ht)).mp (h t ht))


public theorem le_depth :
    t ≤ e.depth A B f ↔ e.Strict A (B.shift v (-t)) f := by
  refine ⟨fun ht => ?_, fun h => le_iSup₂_of_le t h le_rfl⟩
  apply lim_aux e ((rat_shift ..).mpr (depth_rat e ((EReal.bot_lt_coe _).trans_le ht).ne'))
  intro s hs
  apply (post e (fits_add v B (show -t+s=-(t-s) by ring)) (Mor.seq_aid f)).1.mpr
  exact of_lt e ((EReal.coe_lt_coe (sub_lt_self _ hs)).trans_le ht)

private theorem strict_iff :
    e.Strict A B f ↔ 0 ≤ e.depth A B f := by
  rw [← EReal.coe_zero,le_depth,neg_zero]
  exact (post e (fits_zero v B) (Mor.seq_aid f)).1.symm


private theorem raw_zero_iff (hf : e.Strict A B f) (ht : 0 ≤ t) :
    raw e A B f t = 0 ↔ t ≤ e.depth A B f := by
  have nn : 0 ≤ raw e A B f t := by rw [raw_eq _ _ _ _ ht]; exact mul_nonneg ht (q_nonneg ..)
  rw [le_depth,le_antisymm_iff,and_iff_left nn,← ENNReal.ofReal_eq_zero]
  have h := target_loss e hf.rat ht
  rw [hf.loss,add_zero] at h
  rw [← h]
  exact ⟨fun k => ⟨(rat_shift ..).mpr hf.rat,k⟩,fun k => k.loss⟩

public theorem q_zero (hf : e.Strict A B f) (ht : 0 < t) :
    e.q A B f t = 0 ↔ t ≤ e.depth A B f := by
  rw [← raw_zero_iff e hf ht.le,raw_eq _ _ _ _ ht.le,mul_eq_zero]
  exact (or_iff_right ht.ne').symm

section
omit [Serre.Available]

private theorem cmp {x y : EReal} (h : ∀ a : ℝ, a ≤ x → a ≤ y) : x ≤ y := by
  by_contra! lt
  obtain ⟨a,l,g⟩ := EReal.exists_between_coe_real lt
  exact l.not_ge (h _ g.le)

private theorem ext {x y : EReal} (h : ∀ a : ℝ, a ≤ x ↔ a ≤ y) : x = y :=
  le_antisymm (cmp fun a => (h a).mp) (cmp fun a => (h a).mpr)

public theorem cmp_add {x y z : EReal}
    (h : ∀ a b : ℝ, a ≤ x → b ≤ y → ((a+b : ℝ) : EReal) ≤ z) : x+y ≤ z := by
  apply EReal.add_le_of_forall_lt
  intro a ha b hb
  obtain ⟨s,l,m⟩ := EReal.exists_between_coe_real ha
  obtain ⟨t,g,n⟩ := EReal.exists_between_coe_real hb
  exact (add_le_add l.le g.le).trans (by rw [← EReal.coe_add]; exact h s t m.le n.le)

private theorem push (a b : ℝ) (z : EReal) :
    a ≤ z + b ↔ ((a - b : ℝ) : EReal) ≤ z := by
  conv_rhs => rw [← (EReal.addLECancellable_coe b).add_le_add_iff_right]
  rw [← EReal.coe_add,sub_add_cancel]

end

public theorem shift_target (A B f s) :
    e.depth A (B.shift v s) f = e.depth A B f + ↑s := by
  apply ext
  intro a
  rw [push,le_depth,le_depth]
  exact (post e (fits_add v B (by ring)) (Mor.seq_aid f)).1

public theorem shift_source (A B f s) :
    e.depth (A.shift v s) B f = e.depth A B f + (-↑s) := by
  apply ext
  intro a
  rw [← EReal.coe_neg,push,le_depth,le_depth,source_swap]
  exact (post e (fits_add v B (by ring)) (Mor.seq_aid f)).1

private theorem delay (hf : e.Strict A B f) {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    e.q A (B.shift v t) f (s+t) * (s+t) = e.q A B f s * s := by
  have d : t ≤ e.depth A (B.shift v t) f := by
    rw [shift_target]
    exact le_add_of_nonneg_left ((strict_iff _).mp hf)
  have w := (strict_iff e).mpr ((EReal.coe_nonneg.mpr ht).trans d)
  have z := (le_depth _).mp d
  rw [add_comm, mul_comm, ← raw_eq _ _ _ _ (add_nonneg ht hs),
    target_raw e w.rat ht hs, (raw_zero_iff e w ht).mpr d,zero_add,raw_eq _ _ _ _ hs,mul_comm]
  have h := post e (fits_add v B (add_neg_cancel t)) (Mor.seq_aid f)
  rw [h.2 z, (post e (fits_zero v B) (Mor.seq_aid f)).2 (h.1.mp z)]


private theorem depth_wr (hf : A.Rat B f) (hc : 0 < C.rank) :
    e.depth (A.tensor C) (B.tensor C) (f ▷ₐ C.gen) = e.depth A B f := by
  apply ext
  intro a
  rw [le_depth,le_depth]
  exact ((post e (fits_wr v B C (-a)) (Mor.seq_aid _)).1.symm.trans
    (swr_iff e ((rat_shift ..).mpr hf) hc))


private theorem depth_neg (A B f) : e.depth A B (-f) = e.depth A B f := by
  apply ext
  intro a
  rw [le_depth,le_depth]
  exact ⟨fun h => neg_neg f ▸ sneg h,sneg⟩

private theorem depth_seq (A B C f g) :
    e.depth A B f + e.depth B C g ≤ e.depth A C (f ≫ₐ g) := by
  apply cmp_add
  intro a b
  rw [le_depth,le_depth,le_depth]
  intro h k
  have l := sseq h ((both e (-a)).mpr k)
  exact (post e (fits_add v C (by ring)) (Mor.seq_aid _)).1.mp l

private theorem q_aid (A s) : e.q A A (aid _) s = A.rank := by
  apply tendsto_nhds_unique_of_eventuallyEq (q_limit ..) tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : 0 < t := (le_max_right s 0).trans_lt ht
  obtain ⟨w,hw,k⟩ := e.exists_watch_trace h.le
  apply mul_left_cancel₀ h.ne'
  rw [q_watch (integral e A.integral_aid) h.le k, w.sp_aid, Length.rk_aid,
    w.rank_bundle,hw,A.rank_eq_rk]

public theorem rules : e.DepthRules where
  le_depth := le_depth e
  strict_iff := strict_iff e
  depth_rat := depth_rat e
  q_eq_zero := q_zero e
  pole hf ht := by rw [← EReal.coe_neg,le_depth,neg_neg,pole_aux e hf ht]
  depth_zero A B := top_unique (cmp fun a _ =>
    (le_depth e).mpr (integral e (Bundle.integral_zero ..)))
  strict_integral := integral e
  depth_add A B f g := by
    apply cmp
    intro a
    rw [le_min_iff,le_depth,le_depth,le_depth]
    exact fun h => sadd h.1 h.2
  depth_neg := depth_neg e
  depth_seq := depth_seq e
  depth_shift_source := shift_source e
  depth_shift_target := shift_target e
  depth_wr := depth_wr e
  q_nonneg A B f := q_nonneg e A B f
  q_mono A B f := q_mono e A B f
  q_continuous A B f := q_continuous e A B f
  q_le h := q_le e h.rat
  q_aid := q_aid e
  q_map A B f := by rw [Place.Eval.q,Bundle.im_map]
  q_add := q_add
  q_seq := q_seq
  q_wr h := q_wr e h.rat
  q_shift h s := (both_forward e h s).2
  q_shift_target h := delay e h
  closed_strict := closed_strict

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step
