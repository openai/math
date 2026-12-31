module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Trim
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotTape.Cheap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.KernelCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotScalar.Valid.Rank
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotsSamples

/-!
# Aligning a box across return germs

Far-left cheapness of scalar slots under real translations. Geometry of lens
comparison for scalar shifts at return germs.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose

open Langlands

open Langlands.ArithmeticIntersections Langlands.TimeGroup
open scoped Langlands.Ac

variable {R : Arith} {P : PrimePlaces R} {U : Set Nat.Primes} {L : ℝ}
variable {X : Type} [MeasurableSpace X] {t : SlotTape R L X} {σ : Measure X}
  {A B : Box L} {q : Probe L}

theorem slot_cheap (v : t.Valid P U σ) (cheap : t.Cheap σ q) (fit : B.mass ≤ t.width) :
    t.base.Cheap (fun n => t.slot (B.shift (-n))) := by
  intro ε he
  choose C tr rat near using fun u => exists_trim (B.shift u) t.mult he
  let K := Icc (-1 : ℝ) 0
  obtain ⟨s, _, cover⟩ := (show IsCompact K from isCompact_Icc).elim_nhds_subcover
    (fun u => {r | Trim (C u) (B.shift r)}) (fun u _ => (tr u).evShift)
  have hw : ∀ᶠ n : ℤ in atTop, ∀ u ∈ s,
      Paid t.base (t.slot ((C u).shift (-(n:ℝ)))) ε := by
    rw [eventually_all_finset]
    exact fun u _ => cheap.scalar (rat u)
      ((tr u).mass_lt.trans_le ((mass_shift ..).trans_le fit)) ε he
  have hf : Tendsto (Int.floor : ℝ → ℤ) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    exact (eventually_ge_atTop (b:ℝ)).mono fun n h => Int.le_floor.mpr h
  filter_upwards [hf.eventually hw] with n hn
  let r := -Int.fract n
  have hr : r ∈ K :=
    ⟨neg_le_neg (Int.fract_lt_one n).le, neg_nonpos.mpr (Int.fract_nonneg n)⟩
  obtain ⟨u, hu, ht⟩ := mem_iUnion₂.mp (cover hr)
  change Trim (C u) (B.shift r) at ht
  refine ⟨t.slot ((C u).shift (-⌊n⌋)), ?_, ?_⟩
  · have hx := shift_mono (-(⌊n⌋:ℝ)) ht.le
    have heq : r + -(⌊n⌋:ℝ) = -n := by unfold r Int.fract; ring
    rw [shift_shift, heq] at hx
    rw [dist_comm, v.toValid.dist_slot_of_le hx ((mass_shift ..).trans_le fit)]
    simpa only [mass_shift] using (near u).le
  · rw [zero_sub, EReal.coe_neg, EReal.neg_le]
    exact hn u hu

theorem germ_lens (γ : ReturnGerm P) (h : Trim A B)
    {b : ℝ} (hb : 0 < b) (ha : b ≤ (B.age - A.age) * A.band.lower) :
    ∀ᶠ i in γ.filter, Lens i.2.1 (-1) A (B.shift (-γ.time + -i.1)) (b * deltaPrime i.2.1) := by
  have hp : Tendsto (fun i => pTime i - γ.time) γ.filter (𝓝 0) :=
    (sub_self γ.time) ▸ γ.tendsto_time.sub_const γ.time
  filter_upwards [hp.eventually h.evShift_zero] with i hi
  refine ⟨?_, h.age, mul_pos hb (weightP_pos _), ?_⟩
  · have hl := shift_mono ((↑(-1:ℤ):ℝ) * logPrime i.2.1) hi.le
    rw [shift_shift, show pTime i - γ.time + (↑(-1:ℤ):ℝ) * logPrime i.2.1 =
      -γ.time + -i.1 by unfold pTime; push_cast; ring] at hl
    exact hl.1
  · rw [aperture_back]
    exact mul_le_mul_of_nonneg_right ha (weightP_pos _).le

theorem shifted_germ_lens (γ : ReturnGerm P) (h : Trim A B) (z : ℝ)
    {b : ℝ} (hb : 0 < b) (ha : b ≤ (B.age - A.age) * A.band.lower * Real.exp z) :
    ∀ᶠ i in γ.filter, Lens i.2.1 (-1) (A.shift z)
      (B.shift (z + -γ.time + -i.1)) (b * deltaPrime i.2.1) := by
  have low : (A.shift z).band.lower = A.band.lower * Real.exp z := Real.exp_add ..
  simpa only [shift_shift, add_assoc] using
    germ_lens γ (h.shift z) hb (by rw [low, ← mul_assoc]; exact ha)

open Arith

/-- Evaluated gap is translation invariant between windows. -/
private theorem slide [TangentAPI] {p} (g : (P.spec p).Good) (e : (P.place p).Eval) {r : ℝ} (_hr : 0 < r)
      (A : R.Bundle) (x y : A.Cut) :
    e.gap (P.sp p (-r) 0 A x) (P.sp p (-r) 0 A y) =
    e.gap (P.sp p 0 r A x) (P.sp p 0 r A y) := by
  have := g
  simp only [PrimePlaces.sp, e.winGap_duration, width, sub_zero, zero_sub, neg_neg]

theorem eval_mono {p a b X} (e : (P.place p).Eval) {U V : Sb (P.reduce p a b X)} :
    U ≤ V → e.len U.obj ≤ e.len V.obj :=
  fun h => (e.subrank ((P.place p).isLocal_reduce a b X)).mono h

theorem eval_sup_le {p a b X} (e : (P.place p).Eval) (U V : Sb (P.reduce p a b X)) :
    e.len (U ⊔ V).obj ≤ e.len U.obj + e.len V.obj :=
  (le_add_of_nonneg_right (e.len_nonneg (U ⊓ V).obj)).trans_eq
    ((e.subrank ((P.place p).isLocal_reduce a b X)).mod U V)

variable [EvalRank]

theorem len_sp {p} [(P.spec p).Good] (e : (P.place p).Eval) {r : ℝ} (hr : 0 < r)
    {D : R.Bundle} (x : D.Cut) :
    e.len (P.sp p 0 r D x).obj = r * rk x := by
  rw [PrimePlaces.sp, e.len_sp, width, sub_zero, max_eq_left hr.le]
  rfl

variable [TangentAPI]

private theorem directed_le (γ : ReturnGerm P) {D : R.Bundle} {b m ε : ℝ}
    (hb : 0 < b) {x y : ℝ → D.Cut} (hx : ∀ n, rk (x n) = m)
    (h : ∀ᶠ i in γ.filter,
      let p := i.2.1
      let r := b * deltaPrime p
      (P.spec p).Good ∧ r * (m - ε) ≤ i.2.evaluation.len
        (P.sp p 0 r D (x i.1) ⊓ P.sp p 0 r D (y i.1)).obj) :
    γ.directed D b x y ≤ b * ε := by
  have aux {f : PIndex P → ℝ} (ha : ∀ᶠ i in γ.filter, f i ∈ Icc 0 (b*ε)) :
      γ.lim f ≤ b*ε := by
    obtain ⟨z,hz,k⟩ := isCompact_Icc.ultrafilter_le_nhds (γ.ultra.map f)
      (le_principal_iff.mpr (show (Icc 0 (b*ε)) ∈ _ from ha))
    have e : γ.lim f = z := (show Tendsto f γ.filter _ from k).limUnder_eq
    exact e.trans_le hz.2
  apply aux
  filter_upwards [h] with i hi
  have dp : 0 < deltaPrime i.2.1 := weightP_pos _
  let p := i.2.1
  let r := b * deltaPrime p
  let e := i.2.evaluation
  have hp : (P.spec p).Good := hi.1
  have hr : 0 < r := mul_pos hb dp
  change e.gap (P.sp p (-r) 0 D _) (P.sp p (-r) 0 D (y i.1)) / deltaPrime p ∈ _
  rw [slide hp _ hr, Place.Eval.gap]
  refine ⟨div_nonneg (sub_nonneg.mpr (eval_mono _ inf_le_left)) dp.le, (div_le_iff₀ dp).mpr ?_⟩
  rw [len_sp e hr, hx]
  exact (sub_le_sub_left hi.2 (r*m)).trans_eq (by dsimp [r,p]; ring)

theorem distance_le (γ : ReturnGerm P) {D : R.Bundle} {b m ε : ℝ}
    (hb : 0 < b) {x y : ℝ → D.Cut} (hx : ∀ n, rk (x n) = m) (hy : ∀ n, rk (y n) = m)
    (h : ∀ᶠ i in γ.filter,
      let p := i.2.1
      let r := b * deltaPrime p
      (P.spec p).Good ∧ r * (m - ε/2) ≤ i.2.evaluation.len
        (P.sp p 0 r D (x i.1) ⊓ P.sp p 0 r D (y i.1)).obj) :
    γ.distance D b x y ≤ b * ε := by
  rw [show b*ε = b*(ε/2) + b*(ε/2) by ring]
  refine add_le_add (directed_le γ hb hx h) (directed_le γ hb hy ?_)
  filter_upwards [h] with i hi
  dsimp only
  rw [inf_comm]
  exact hi

variable [IsDense R]

/-- Scalar slots are core families for *every* sample and translate by time. -/
theorem slot_core (hv : t.Valid P U σ) (cheap : t.Cheap σ q)
    (valid : P.ValidOn U) (cof : U ∈ cofinite) (fit : B.mass ≤ t.width)
    {G : Type} [Group G] [TopologicalSpace G] (s : Sample P G) :
    s.IsCoreFamily t.base (fun z => t.slot (B.shift z.1.toAdd)) where
  neutral := hv.neutral
  visible _ := t.base.visible_of_dense _
  continuous := (hv.toValid.continuous_slot_shift fit).comp continuous_fst.toAdd
  cheap z := by
    have h := slot_cheap hv cheap ((mass_shift B z.1.toAdd).trans_le fit)
    simpa only [shift_shift] using! h
  matching := by
    intro ε he
    obtain ⟨A,tr,_,near⟩ := exists_trim B t.mult (half_pos he)
    refine ⟨_, mul_pos (sub_pos.mpr tr.age) A.band.lower_pos, ?_⟩
    intro z γ _ b hb ha
    let u := z.1.toAdd
    change γ.distance _ _ (fun _ => t.slot (B.shift u))
      (fun n => t.slot (B.shift (u + -γ.time + -n))) ≤ _
    have bfit x := (mass_shift B x).trans_le fit
    have rank x : rk (t.slot (B.shift x)) = t.mult * B.mass := by
      rw [hv.toValid.rk_slot (bfit x), mass_shift]
    apply distance_le γ hb (fun _ => rank _) (fun _ => rank _)
    filter_upwards [shifted_germ_lens γ tr u hb ha, γ.tendsto_prime.eventually cof] with i lens hp
    have good := valid.spec hp
    have tt := (tr.shift u).le
    have afit := (mass_mono tt).trans (bfit u)
    refine ⟨good, le_trans ?_ (eval_mono _ (le_inf ?_
      (hv.lens hp (by decide) afit (bfit _) lens)))⟩
    · rw [len_sp _ lens.pos, hv.toValid.rk_slot afit, mass_shift]
      exact mul_le_mul_of_nonneg_left (by linarith only [near]) lens.pos.le
    · exact (P.spec _).sp_mono _ _ _ (hv.mono tt (bfit _))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose
