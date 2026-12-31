module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowTransition
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Reading
import all OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Padding

/-!
# Score depth at evaluations and pitch circles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections
open Shadow Standard
open scoped Ac

variable {B : Base} [B.R.NeutralTensor]

variable {T : Tower B} [SecondCountableTopology T.K]

namespace Level

variable (L : T.Level) [L.CompactLaws]

abbrev center {p} (e : Evaluations B p) : L.Pt := (L.compactPt p e).pt

theorem center_over {p} (e : Evaluations B p) : L.circles.over p (L.center e) :=
  ⟨_, CompactLaws.label_compactPt .., rfl⟩

theorem over_iff {p x} : L.circles.over p x ↔ ∃ e : Evaluations B p, L.center e = x := by
  constructor
  · rintro ⟨a,h,rfl⟩
    have k : ∀ v, a.label = v → ∃ e, (L.compactPt v e).pt = a.pt := by
      rintro _ rfl
      exact ⟨a.eval, by rw [a.compactPt_eval]⟩
    exact k _ h
  · rintro ⟨e,rfl⟩; exact L.center_over e

variable [L.CoreScores]

theorem wire_eval {X Y : B.R.NG} {f : Mor X Y} (hf : L.wires.score.rat f)
    (v) (e : (B.compact v).Eval) :
    L.wires.score.depth (L.compactPt v e).pt f = e.depth (B.R.ofNG X) (B.R.ofNG Y) f ∧
    ∀ t, L.wires.score.q (L.compactPt v e).pt t f =
      e.q (B.R.ofNG X) (B.R.ofNG Y) f t := by
  generalize ha : L.compactPt v e = a
  have h : a.label = v := by rw [← ha]; simp
  have he : L.tangent e = a.point := by rw [← ha]; exact (CompactLaws.point_compactPt ..).symm
  subst v
  exact ⟨L.depth_eval hf _ e he, L.q_eval hf _ e he⟩

variable [ap : T.ApertureRules]

include ap

theorem center_pole {p} (e : Evaluations B p) {x} (h : L.score.rat x) (a : ℝ) :
    (T.ambientAperture e).pole a x ↔ -↑a ≤ L.score.depth (L.center e) x := by
  obtain ⟨w,f,rfl⟩ := L.frame_good.toSound.cover x
  have m := (L.frame_good.pres w).rat_iff.mp h
  rw [(L.frame_good.pres w).depth _ m, (L.wire_eval m p e).1]
  exact ApertureRules.pole e w a f

variable [B.R.Spot]

theorem center_q {p} (e : Evaluations B p) {x}
    (h : L.score.StrictAt (L.center e) x) :
    (∀ t, (T.aperture e).q 0 t x = L.score.q (L.center e) t x) ∧
    Continuous (fun t => L.score.q (L.center e) t x) := by
  obtain ⟨w,f,rfl⟩ := L.frame_good.toSound.cover x
  let y := B.R.ofNG w.baseObj
  have m := (L.frame_good.pres w).rat_iff.mp h.rat
  have d := (L.frame_good.pres w).depth (L.center e) m
  have r := d ▸ h.ok
  have k : L.wires.score.StrictAt (L.center e) f := ⟨m,r⟩
  have i := L.wire_eval m p e
  have z : 0 ≤ e.depth y y f := r.trans_eq i.1
  have eq t : L.score.q (L.center e) t (L.frame.put w f) =
      e.q y y f t / L.wires.size w.obj := by
    rw [(L.frame_good.pres w).q t k,i.2,div_eq_mul_inv]
    rfl
  constructor
  · intro t
    have wp : wPole e w 0 f := by unfold wPole; simpa using z
    refine (ApertureRules.q e wp t).trans ?_
    rw [eq]
    exact congrArg (· / _) (e.qShift_zero z t)
  · exact ((e.spot.q_continuous ..).div_const _).congr (fun t => (eq t).symm)

end Level

open Level TimeGroup

variable (T)

private abbrev clock (t : ℝ) : T.low.Z := time T.low.ground t

omit [B.R.NeutralTensor] [SecondCountableTopology T.K] in
theorem scalar_unique : Subsingleton T.low.K := by
  change Subsingleton (⊥ : LieQuotient T.K).G
  constructor
  intro x y
  obtain ⟨x,rfl⟩ := LieQuotient.proj_surjective _ x
  obtain ⟨y,rfl⟩ := LieQuotient.proj_surjective _ y
  simp [LieQuotient.proj_eq]

section
variable [T.low.CompactLaws]

private theorem pitch_fix {p : Nat.Primes} (a : T.low.CompactPt)
    (ha : a.label = some p) (t : ℝ) :
    clock T t • a = a ↔ (t : Pitch p) = 0 := by
  have r := a.times t
  rw [ha, Place.ratEquiv_symm_some, Place.finite_times, FinPlace.q_rat] at r
  change t ∈ AddSubgroup.zmultiples (Real.log
    ((FinPlace.ratEquiv (FinPlace.ratEquiv.symm p)).val : ℝ)) ↔ _ at r
  rw [Equiv.apply_symm_apply] at r
  rw [AddCircle.coe_eq_zero_iff]
  rw [AddSubgroup.mem_zmultiples_iff] at r
  rw [r]
  refine ⟨fun h => ⟨_, h,rfl⟩, ?_⟩
  rintro ⟨z,e,rfl⟩
  have : clock T z.1.toAdd = z := Prod.ext rfl ((scalar_unique T).allEq _ _)
  rwa [this]
private theorem pitch {p : Nat.Primes} (a : T.low.CompactPt)
    (ha : a.label = some p) (x y : ℝ) (h : (x : Pitch p) = y) :
    clock T x • a = clock T y • a := by
  have k : ((x-y : ℝ) : Pitch p) = 0 := by rw [AddCircle.coe_sub,h,sub_self]
  have m : clock T y * clock T (x-y) = clock T x :=
    (time_add ..).symm.trans (congrArg (clock T) (add_sub_cancel ..))
  rw [← m,mul_smul,(pitch_fix T a ha _).mpr k]

private theorem spin {p : Nat.Primes} (a : T.low.CompactPt)
    (ha : a.label = some p) :
    ∃ R : Set T.low.Z, IsCompact R ∧ ∀ b : T.low.CompactPt,
      b.label = some p → ∃ z ∈ R, z • a = b := by
  let d := Real.log (p.val : ℝ)
  have pos : 0 < d := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  have c : Continuous (clock T) := continuous_id.prodMk continuous_const
  refine ⟨_, (isCompact_Icc (a := 0) (b := 0+d)).image c, ?_⟩
  intro b hb
  obtain ⟨z,rfl⟩ := (a.label_eq b).mp (ha.trans hb.symm)
  let x := z.1.toAdd
  have e : clock T x = z := Prod.ext rfl ((scalar_unique T).allEq _ _)
  obtain ⟨n,m,_⟩ := existsUnique_sub_zsmul_mem_Ico pos x 0
  have k : ((x-n • d : ℝ) : Pitch p) = (x : Pitch p) := by
    rw [AddCircle.coe_sub, (AddCircle.coe_eq_zero_iff _).mpr ⟨n,rfl⟩,sub_zero]
  exact ⟨_, ⟨_,Set.Ico_subset_Icc_self m,rfl⟩, by rw [pitch T a ha _ _ k,e]⟩

end
section

section
variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores] [T.ApertureRules]
  [T.Sized] [B.R.Spot]

theorem standard_tone : T.right.Tone where
  over := T.low.center_over
  orbit p := by
    let e : Evaluations B p := Classical.ofNonempty
    obtain ⟨R,c,h⟩ := spin T _ (T.low.label_compactPt p e)
    refine ⟨_, T.low.center_over e, (fun y k => (T.low.center_q e k).2.continuousAt),R,c, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,r,k⟩ := h x hx
    exact ⟨z,r,congrArg CompactPt.pt k⟩
  period e x y h := congrArg CompactPt.pt (pitch T _ (T.low.label_compactPt _ e) x y h)
  rank _ := rfl
  pole e _ _ h _ depth := ⟨(T.low.center_pole e h _).mpr depth,
    fun L _ => ApertureRules.raise L h⟩
  q e _ _ h _ := (T.low.center_q e h).1 _

end

variable [∀ L : T.Level, L.CoreScores] [T.WireTransition]

theorem strengthen {L M : T.Level} (i : L ≤ M) {x} (h : L.score.rat x) : M.score.rat x := by
  obtain ⟨w,f,rfl⟩ := L.frame_good.toSound.cover x
  exact (M.frame_good.pres w).rat_iff.mpr (WireTransition.wireRat_mono i
    ((L.frame_good.pres w).rat_iff.mp h))

abbrev apertureRules [B.R.Spot] (k : Reflect B) (b : Option T.Level) : T.ApertureRules where
  mode := b
  law e := T.apertureAt_laws e k b
  ambient e := Glass.glass T e k
  pole e := T.pole_put e k
  q e _ _ _ h := T.q_put e k ((T.pole_put e k _ _ _).mpr h)
  raise _ := T.strengthen bot_le

theorem stronger_tr {L M : T.Level} (i : L ≤ M) {x} (h : L.score.rat x) (z : M.Z) :
    M.score.tr z x = L.score.tr (TimeGroup.map (projOfLE i) z) x := by
  obtain ⟨w,f,rfl⟩ := L.frame_good.toSound.cover x
  have r := (L.frame_good.pres w).rat_iff.mp h
  rw [(L.frame_good.pres w).tr _ r]
  refine ((M.frame_good.pres w).tr z (WireTransition.wireRat_mono i r)).trans ?_
  exact congrArg (M.frame.put w) (WireTransition.arrowTr_mono i r z)

variable [∀ L : T.Level, L.CompactLaws] [T.ApertureRules] [T.Sized]

theorem included : T.mid.Includes T.right where
  ok := by
    intro S x h
    have r := T.strengthen (L := T.low) (M := T.high) bot_le h.rat
    refine ⟨r,?_, False.elim⟩
    intro p y hp hy
    obtain ⟨e,rfl⟩ := (T.high.over_iff).mp hy
    have n := h.retained hp (T.low.center_over e)
    have k := (T.high.center_pole e r 0).symm.trans (T.low.center_pole e h.rat 0)
    rw [EReal.coe_zero,neg_zero] at k
    exact k.mpr n
  tr := by
    intro x h z
    refine (T.stronger_tr (L := T.low) (M := T.high) bot_le h z).trans ?_
    exact congrArg (fun w => T.low.score.tr w x)
      (Prod.ext rfl ((scalar_unique T).allEq _ _))

variable [B.R.Spot]

/-- All the standard backdrop laws. -/
theorem fabric : T.Fabric where
  good := T.standard_tone.good
  includes := T.included

end

open Cardinal

-- Unfold the capacity for its form as a power.
omit [B.R.NeutralTensor] in
private theorem powerCapacity : ∃ h : Cardinal.{0}, 𝔠 ≤ h ∧ B.capacity = 2 ^ h :=
  ⟨Padding.root _ _ _, (le_max_left ..).trans (le_max_left ..), rfl⟩

omit [B.R.NeutralTensor] in
private theorem poseCapacity : #(Pose (Evaluations B)) ≤ B.capacity := by
  obtain ⟨h,hc,e⟩ := powerCapacity (B := B)
  rw [e]
  apply Scope.pose_size hc
  intro p
  rw [← e]
  have i : Function.Injective (fun e : Evaluations B p => e.len) :=
    fun _ _ k => Arith.Place.Eval.ext (fun x _ => congrFun k x)
  exact (mk_le_of_injective i).trans B.point_capacity

variable [T.ApertureRules]

/-- Size bounds imply availability of a palette on all standard poses. -/
theorem sized : T.Sized := by
  refine ⟨⟨B.generalPalette _ poseCapacity ?_⟩⟩
  have h (l : Probe (Evaluations B)) (s) :
      #((T.scope.lens l).model.onWord s) ≤ B.capacity := by
    apply ((T.scope.lens l).model_size s).trans
    rw [mk_arrow, lift_id, lift_id, mk_nat]
    exact (power_le_power_right (B.onWord_capacity s)).trans (le_of_eq B.seq_capacity)
  rintro ⟨(_ | l | l),_⟩ s
  · exact B.onWord_capacity s
  · exact h l s
  · exact h l s

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
