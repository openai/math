module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Mill.Energy
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.RayGear
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.PairGear
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Chamber.Cool
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Bath
import OAI.NumberTheory.Langlands.EN.CapBasic

/-!
# Paying for the repair

Given a zoom state y, pay to promote a marker probe r(h)
on f. The obvious cost is the cost of the probe. But we can
save from it thanks to a pairing bound towards a test ray.

Test ray: read the marker probe at s on the difference between
a fresh register and f.
We have a ray pairing bound s L for y tensored with an
anchor at height ≥ h. This persists (in leading order):

* replacing the high anchor by r(h), by interpolation;
* strengthening y;
* undoing the shear, grading to the fresh register
  (the test ray is now r itself).

This controls the cost of promotion, which uses the other grade piece.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT Lab Real Filter

variable {G : Geo finiteKit} {X : L} {A : AL}

private def Lead (x : State G X) (a : ℝ → State G X) (u b : ℝ) : Prop :=
  ∃ c : ℝ, ∀ t : ℝ, 0 ≤ t → dist x (a t)^2 ≤ u*t^2 - 2*t*b + c

namespace Lead

variable {x y : State G X} {a : ℝ → State G X} {u b : ℝ}

private lemma of_pair (sq : ∀ t, 0 ≤ t → dist (a t) 0 ^ 2 = u*t^2)
    (h : ∀ t, 0 ≤ t → t*b ≤ pairing x (a t)) :
    Lead x a u b := by
  refine ⟨dist x 0 ^ 2, fun t ht => ?_⟩
  have e := h t ht
  rw [pairing,sq _ ht] at e
  linarith only [e]

private lemma mix [RayGear] {s} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (h : Lead x a u b) (k : Lead y a u 0) :
    Lead (interp x y s) a u ((1-s)*b) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,k⟩ := k
  refine ⟨(1-s)*c+s*d,fun t ht => (RayGear.cat _ _ hs _).trans ?_⟩
  have gap := sub_nonneg.mpr hs.2
  linarith only [mul_le_mul_of_nonneg_left (h t ht) gap,
    mul_le_mul_of_nonneg_left (k t ht) hs.1,
    mul_nonneg (mul_nonneg hs.1 gap) (sq_nonneg (dist x y))]

private lemma bound (lead : Lead x a u b)
    (sq : ∀ t, 0 ≤ t → dist (a t) 0 ^ 2 = u*t^2)
    {L : ℝ} (up : ∀ t, 0 ≤ t → pairing x (a t) ≤ t*L) : b ≤ L := by
  obtain ⟨c,h⟩ := lead
  by_contra! e
  obtain ⟨t,ht,p⟩ := (eventually_ge_atTop (0:ℝ) |>.and
    (eventually_gt_atTop ((c-dist x 0 ^ 2)/(2*(b-L))))).exists
  have v := up t ht
  rw [pairing,sq _ ht] at v
  rw [div_lt_iff₀ (by linarith only [e])] at p
  linarith only [p,v,h t ht]

private lemma radius (lead : Lead x a u b)
    (sq : ∀ t, 0 ≤ t → dist (a t) 0 ^ 2 = u*t^2)
    (hu : 0 ≤ u) :
    b ≤ √u * dist x 0 := by
  refine lead.bound sq (fun t ht => ?_)
  have e : dist (a t) 0 = √u*t :=
    (sq_eq_sq₀ dist_nonneg (by positivity)).mp (by rw [sq _ ht, mul_pow,sq_sqrt hu])
  rw [pairing,e]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le x (a t) 0) 2
  rw [sq_abs,e] at h
  linarith only [h]
end Lead

private structure Probe (r : ℝ → Em G A) (u : ℝ) : Prop where
  pos : 0 ≤ u
  low (t) : LowAll (r t).state 0
  high {t} : 0 ≤ t → r t ≤ Em.c G A t
  sq (t) : 0 ≤ t → dist (r t).state 0 ^ 2 = u*t^2
  len (t) : 0 ≤ t → lon (r t).state = u*t
  contract {t s} : 0 ≤ t → s ∈ Set.Icc (0:ℝ) 1 →
    interp 0 (r t).state s = (r (s*t)).state

private abbrev twist (f : Map X A.lab) (r : ℝ → Em G A) (t) :=
  push (shear A f) (0 ⊗ₑ (r t).state)

namespace Probe

variable {u : ℝ} {r : ℝ → Em G A} (p : Probe r u)
include p


private lemma pair_half [RayGear] {a s} (ha : 0 ≤ a) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    a*(u*(s*a)) ≤ pairing (r (s*a)).state (r a).state := by
  have cat := RayGear.cat 0 (r a).state hs (r a).state
  rw [p.contract ha hs,dist_self,dist_comm 0,p.sq _ ha] at cat
  rw [pairing,p.sq _ ha,p.sq _ (mul_nonneg hs.1 ha)]
  linarith only [cat]

private lemma pair_two [RayGear] {a b} (ha : 0 ≤ a) (hb : a ≤ b) :
    b*(u*a) ≤ pairing (r a).state (r b).state := by
  rcases eq_or_lt_of_le (ha.trans hb) with e|pos
  · have h : a = 0 := le_antisymm (hb.trans_eq e.symm) ha
    rw [h,← e,pairing,dist_self,p.sq _ le_rfl]; norm_num
  have s : a/b ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one pos).mpr hb⟩
  simpa only [div_mul_cancel₀ _ pos.ne'] using p.pair_half pos.le s

private lemma pair [RayGear] {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b*(u*a) ≤ pairing (r a).state (r b).state := by
  rcases le_total a b with h|h
  · exact p.pair_two ha h
  · have e := p.pair_two hb h
    rw [pairing] at *
    rw [dist_comm (r a).state (r b).state]
    linarith only [e]


variable {y z : State G X} {f : Map X A.lab}

private lemma twist_sq (t) (ht : 0 ≤ t) :
    dist (twist f r t) 0 ^ 2 = u*t^2 := by
  rw [twist,dist_push_zero,dist_tens_zero_sq,p.sq _ ht]
  simp

/-- Neutral endpoint for the high-anchor interpolation. -/
private lemma neutral [RayGear] {s} (hs : 0 ≤ s) (lo : LowAll y 0) :
    Lead (y ⊗ₑ warm (r s).state (-s)) (twist f r) u 0 := by
  have e : Emits A (anchor G A.lab s) (r s).state := p.high hs
  have w := e.warm (-s)
  rw [warm_anchor,add_neg_cancel] at w
  have fix := (lo A f).emit.trans_id w
  refine Lead.of_pair p.twist_sq (fun t ht => ?_)
  rw [← fix.eq,twist,pairing_push,pairing_tens,pairing_warm,p.len _ ht]
  have zero : pairing y 0 = 0 := by simp [pairing]
  linarith only [zero,p.pair hs ht]

private lemma ready [RayGear] [PairGear] (lo : LowAll y 0) {h L} (hh : 0 ≤ h)
    (test : ∀ H, h ≤ H → ∀ t, 0 ≤ t →
      t*L ≤ pairing (y ⊗ₑ anchor G A.lab H) (twist f r t))
    (s) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    Lead (y ⊗ₑ (r h).state) (twist f r) u ((1-s)*L) := by
  have gap := sub_pos.mpr hs.2
  have big : h ≤ h/(1-s) :=
    (le_div_iff₀ gap).mpr (by nlinarith [hs.1])

  have ok := Set.Ioo_subset_Icc_self hs
  have temp := div_nonneg hh hs.1.le
  have m := Lead.mix ok (Lead.of_pair p.twist_sq (test _ big))
    (p.neutral temp lo)
  rw [PairGear.interp_right _ _ _ _ ok,p.contract temp ok,
    mul_div_cancel₀ _ hs.1.ne',mul_neg,mul_div_cancel₀ _ hs.1.ne',
    mul_div_cancel₀ _ gap.ne',add_neg_cancel,warm_zero] at m
  exact m

variable [Gear] [PairGear] [Control G] [Split G]

private lemma cross {h L}
    (st : Strengthens z y)
    (lead : Lead (y ⊗ₑ (r h).state) (twist f r) u L) :
    Lead (grade (joined (r h) z f)).1 (fun t => (r t).state) u L := by
  let gate := (shear A f).symm.trans (.swap ..)
  obtain ⟨a,e⟩ := st.error
  obtain ⟨b,k⟩ := lead
  refine ⟨b+a,fun t ht => (PairGear.grade_fst _ _).trans ?_⟩
  have eq : push gate (twist f r t) = (r t).state ⊗ₑ 0 := by
    unfold gate
    rw [twist,push_trans,push_symm_push,push_swap]
  rw [← eq]
  change dist (push gate _) _ ^ 2 ≤ _
  rw [dist_push,← add_assoc]
  have low : LowAll (twist f r t) 0 :=
    (Flow.gate _ _ id).low (Gear.low_prod low_origin (p.low t))
  exact (e _ low).trans (add_le_add (k t ht) le_rfl)

private lemma save [RayGear] {h L} (hh : 0 ≤ h)
    (lo : LowAll y 0) (st : Strengthens z y)
    (test : ∀ H, h ≤ H → ∀ t, 0 ≤ t →
      t*L ≤ pairing (y ⊗ₑ anchor G A.lab H) (twist f r t)) :
    let q := (grade (joined (r h) z f)).1
    L ≤ lon q ∧ 2*h*L - u*h^2 ≤ dist q 0 ^ 2 := by
  intro q
  have jl : LowAll (joined (r h) z f) 0 :=
    (Flow.gate _ _ id).low (Gear.low_prod (st.maint.low lo) (p.low h))

  have ql : LowAll q 0 := (Flow.fst _ id).low jl
  have lead (s) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
      Lead q (fun t => (r t).state) u ((1-s)*L) :=
    p.cross st (p.ready lo hh test _ hs)
  have step {d : ℝ} (k : ∀ s ∈ Set.Ioo (0:ℝ) 1, (1-s)*L ≤ d) : L ≤ d := by
    open scoped Topology in
    have lim : Tendsto (fun s : ℝ => (1-s)*L) (𝓝[>] 0) (𝓝 L) := by
      have i : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub i).mul_const L
    exact le_of_tendsto lim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) (fun s => k s))
  have bound : L ≤ √u * dist q 0 :=
    step fun s hs => (lead s hs).radius p.sq p.pos
  refine ⟨step fun s hs => (lead s hs).bound p.sq
    (fun t ht => PairGear.ceiling ql (p.high ht)),?_⟩
  linarith only [mul_le_mul_of_nonneg_left bound hh, sq_nonneg (dist q 0 - √u * h),
    congrArg (fun x => x*h^2) (sq_sqrt p.pos)]

private lemma price [RayGear] {h error δ} (hh : 0 ≤ h)
    (lo : LowAll y 0) (st : Strengthens z y)
    (test : ∀ H, h ≤ H → ∀ t, 0 ≤ t →
      t*(u*h-error) ≤ pairing (y ⊗ₑ anchor G A.lab H) (twist f r t))
    (hδ : 0 ≤ δ) :
    cost δ (promote (r h) z f) ≤ cost δ z + (1 + 2*δ*h)*error := by
  obtain ⟨lb,sb⟩ := p.save hh lo st test
  have c := Gear.grade_cost hδ (joined (r h) z f)
  change cost _ _ + cost δ (promote (r h) z f) ≤ cost δ (push _ (z ⊗ₑ (r h).state)) at c
  rw [cost_gate,cost_prod] at c
  unfold cost at c ⊢
  rw [p.len h hh,p.sq h hh] at c
  linarith only [lb,mul_le_mul_of_nonneg_left sb hδ,c]

end Probe


open Tensor
open scoped Chamber

public theorem fair [Gear] [RayGear] [PairGear] [Bose.FreshAPI] [OpticAPI]
    (R : Request) (C : Chamber R) [R.M.Energy] (mix : R.M.Mixture) :
    R.Fair := by
  intro h hh y z low read lo st
  have ly : LowAll (R.M.net.send y) 0 := by
    have : FineWeb R.M.net.web :=
      ⟨Network.calibrate mix.toLaw R.M.nonneg
        (fun i => (Mill.Energy.there (M := R.M) i).meter),
        fun i => Mill.Energy.there (M := R.M) i⟩
    exact mix.toLaw.low low
  let f : Map R.X C.F.lab := ⟨C.pick,trivial⟩
  have p : Probe C.target R.u :=
    ⟨R.pos.le,C.target_low, C.target_high,
      fun _ => C.target_sq, fun _ => C.target_len,
      fun {t s} _ hs =>
        ((R.zGeo.box_contracts _ _ _ _ hs.1 hs.2).atFit (C.zoom_rep t).fits).2⟩
  have robust := PairGear.robust (C.target h) z f
  refine ⟨_,robust, ((C.zoom_rep h).reads_iff (robust.maint.low lo)).mpr
    (promote_sees (C.target h) lo f), ?_⟩
  change _ ≤ _ + (1 + 2*R.M.δ*h)*R.height/R.M.net.c
  rw [mul_div_assoc]
  refine p.price (f := f) hh ly st (fun H hH t ht => ?_) R.M.nonneg
  have e := C.transferred_pair mix hh hH (y := y) (fun i => ⟨low i,read i⟩) ht
  rw [C.identify ht] at e
  exact e

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
