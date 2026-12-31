module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MillAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill.Bridge
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.MillAmp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberGradeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLemmas
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill.Face
import OAI.NumberTheory.Langlands.FundamentalCurve.FarCrossing
import OAI.NumberTheory.Langlands.FundamentalCurve.Stability
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic

/-!
# Mill Outcomes via invoices
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill

open ArithmeticIntersections Level Contact _root_.Filter _root_.Topology
open scoped Ac ENNReal

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K] {L : T.Level} [HaveLevelContact] [L.wires.Laws]
  {q : LieQuotient T.K} {m : Mill q} {A C : Profile q.G}
  {X Y : B.R.NG} {i : Mor X m.wire} {p : Mor m.wire Y}

namespace Provides
variable (h : m.Provides L A C i p)

private noncomputable abbrev μ (_ : m.Provides L A C i p) (χ : L.CompactPt) :=
  (lie q).contact ((lie q).compactPt χ.label χ.eval)

omit [L.wires.Laws] in
private theorem fee {F : Pattern (TimeGroup q.G)} {x y : L.Z}
    (e : F.pull h.π (x / y) = 0) (χ : L.CompactPt) :
    (F.shift (TimeGroup.map h.π x) (TimeGroup.map h.π y)).toProfile.fee (μ h χ) =
      L.ground.D (F.pull h.π) x y χ := by
  rw [μ, contact_map h.below, CompactLaws.compactPt_eval]
  exact Ground.fee_of_shift (G := L.ground) h.π e χ

include h
omit [B.Valid] [T.Valid] [HaveLevelContact] in
private theorem strict : L.wires.score.Strict (i ≫ₐ p) :=
  L.wires.seq.strict h.into.firm.strict h.onto.firm.strict

private theorem depth (cp : CompactInvoice L)
    {F : Profile q.G} (her : Erodes A F C) (χ : L.CompactPt) :
    ↑(F.fee (μ h χ)) ≤ L.wires.score.nu χ (i ≫ₐ p) := by
  have hf := (strict h).strictAt (L.arena.inc χ)
  by_contra! hl
  obtain ⟨d, dx, dy⟩ := EReal.exists_between_coe_real hl
  have dp : 0 < d := by exact_mod_cast hf.ok.trans_lt dx
  have dl : ENNReal.ofReal d ≤ F.fee (μ h χ) := EReal.coe_ennreal_le_coe_ennreal_iff.mp (by
    rw [EReal.coe_ennreal_ofReal, max_eq_left dp.le]; exact dy.le)
  have ep := cp h χ d dp.le
  rw [((lie q).overlapLaw m.works χ.label χ.eval).erode her h.onto.fits h.into.fits dp.le dl,
    Wires.cokernelLength, h.onto.target] at ep
  apply dx.not_ge
  refine (L.wires.score.q_zero_iff hf dp).mp ?_
  unfold mult at ep
  apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left dp.ne'
  linarith only [ep]

private theorem lower (sh : L.MillShift) (cp : CompactInvoice L)
    {F : Pattern (TimeGroup q.G)} (he : Erodes A F.toProfile C) :
    L.ground.Tests L.wires.score.nu (F.pull h.π) (L.compareOp i p) := by
  intro x y
  have er := he.shift_pattern (TimeGroup.map h.π x) (TimeGroup.map h.π y)
  rcases (F.pull h.π).nonneg (x / y) |>.eq_or_lt with e | e
  · exact ⟨fun he => (he.ne e).elim, fun χ => by
      rw [← fee h e.symm χ]
      exact depth (sh h x y) cp er χ⟩
  · have z : L.compareOp i p x y = 0 := (sh h x y).seq_zero (er.le_of_one_pos (by
      simp only [Pattern.pull_apply, map_div] at e
      simp [e, TimeGroup.scale_pos]))
    exact ⟨fun _ => z, fun χ => by rw [z, Scores.nu, L.wires.score.depth_zero]; exact le_top⟩

private noncomputable abbrev cost (χ : L.CompactPt) :=
  ENNReal.ofReal m.mult * (A.crossing C).fee (μ h χ)

omit [L.wires.Laws] in
private theorem cost_sup (cp : CompactInvoice L) (hw : A.mass + C.mass ≤ m.w)
    (hd : Disjoint (Function.support A) (Function.support C)) (χ : L.CompactPt) :
    (⨆ d ≥ 0, ENNReal.ofReal (L.wires.cokernelLength χ d (i ≫ₐ p))) = cost h χ := by
  rw [cost, mult, mul_comm m.t.mult, ENNReal.ofReal_mul m.v_nonneg, mul_assoc]
  rw [μ, ← ((lie q).overlapLaw m.works χ.label χ.eval).length hd hw, ENNReal.mul_iSup]
  refine iSup_congr fun d => ?_
  rw [ENNReal.mul_iSup]
  exact iSup_congr fun hd => by rw [cp h χ d hd, ENNReal.ofReal_mul m.v_nonneg]

omit [L.wires.Laws] in
private theorem cost_settled (cp : CompactInvoice L) (hw : A.mass + C.mass ≤ m.w)
    (hd : Disjoint (Function.support A) (Function.support C))
    {U : Profile q.G} (hc : Caps A C U) (χ : L.CompactPt) (d : ℝ)
    (hd₀ : 0 ≤ d) (hu : U.fee (μ h χ) ≤ ENNReal.ofReal d) :
    ENNReal.ofReal (L.wires.cokernelLength χ d (i ≫ₐ p)) = cost h χ := by
  rw [cost, mult, mul_comm m.t.mult, ENNReal.ofReal_mul m.v_nonneg, mul_assoc]
  rw [cp h χ d hd₀, ENNReal.ofReal_mul m.v_nonneg,
    ((lie q).overlapLaw m.works χ.label χ.eval).at_cap hd hc hw hd₀ hu]

omit [L.wires.Laws] in
private theorem bill_shift (sh : L.MillShift) (x y : L.Z)
    (hd : Disjoint (Function.support (A.right (TimeGroup.map h.π x)))
      (Function.support (C.right (TimeGroup.map h.π y)))) :
    h.bill x y = cost (sh h x y) := by
  funext χ
  rw [bill, ← fee]
  · rw [Pattern.crossing_shift, Pattern.toProfile_crossing]
  · have e := Pattern.crossing_at_one _ _ hd
    rw [← Pattern.crossing_shift] at e
    simp only [Pattern.shift_apply, mul_one] at e
    rw [Pattern.pull_apply, map_div]
    exact (mul_eq_zero.mp e).resolve_left (TimeGroup.scale_pos _).ne'

variable [RankQuotients.{0}] [Arith.ChamberGrade]
  (good : ∀ v, (B.compact v).canSpec.Good)
  (sh : L.MillShift) (cp : CompactInvoice L) (wa : WanderingInvoice L)
include good cp wa

private theorem capped (hw : A.mass + C.mass ≤ m.w)
    (hd : Disjoint (Function.support A) (Function.support C)) :
    L.wires.Capped (fun _ => ∞) (cost h) (i ≫ₐ p) := by
  have bound (χ : L.CompactPt) (d : ℝ) (h₀ : 0 ≤ d) :
      ENNReal.ofReal (L.wires.cokernelLength χ d (i ≫ₐ p)) ≤ cost h χ := by
    rw [← cost_sup h cp hw hd]
    exact le_iSup₂_of_le d h₀ le_rfl
  refine ⟨strict h, h.seq_rank hw hd, fun {x} => wa h hw hd x, bound, ?_,
    fun _ _ _ e => ((ENNReal.ofReal_lt_top).not_ge e).elim⟩
  intro (χ : L.CompactPt)
  refine tendsto_order.mpr ⟨fun _ hlo => ?_, fun _ hup =>
    (eventually_ge_atTop 0).mono fun d h₀ => (bound χ d h₀).trans_lt hup⟩
  rw [← cost_sup h cp hw hd] at hlo
  simp only [lt_iSup_iff] at hlo
  obtain ⟨d, h₀, e⟩ := hlo
  filter_upwards [eventually_ge_atTop d] with t ht
  refine e.trans_le (ENNReal.ofReal_le_ofReal ?_)
  rw [cp h χ d h₀, cp h χ t (h₀.trans ht)]
  let := good χ.label
  exact mul_le_mul_of_nonneg_left
    (χ.eval.mono_overlap (B.compact χ.label).canSpec _ _ _ ht) m.v_nonneg

include sh
private theorem separate (hw : A.mass + C.mass ≤ m.w) (x y : L.Z)
    (hd : Disjoint (Function.support (A.right (TimeGroup.map h.π x)))
      (Function.support (C.right (TimeGroup.map h.π y)))) :
    L.wires.Capped (fun _ => ∞) (h.bill x y) (L.compareOp i p x y) := by
  rw [bill_shift h sh x y hd]
  exact capped (sh h x y) good cp wa (by simpa only [Profile.mass_right]) hd

private theorem upper (hw : A.mass + C.mass ≤ m.w)
    {U : Pattern (TimeGroup q.G)} (hc : Caps A C U.toProfile)
    (x y : L.Z) (e : U.pull h.π (x / y) = 0) :
    L.wires.Capped (L.ground.D (U.pull h.π) x y) (h.bill x y) (L.compareOp i p x y) := by
  have c := hc.shift_pattern (TimeGroup.map h.π x) (TimeGroup.map h.π y)
  have hd := c.disjoint_of_one (by
    simp only [Pattern.pull_apply, map_div] at e
    simp [e])
  refine { separate h good sh cp wa hw x y hd with settled := fun χ d h₀ hu => ?_ }
  rw [bill_shift h sh x y hd]
  rw [← fee h e] at hu
  exact cost_settled (sh h x y) cp (by simpa only [Profile.mass_right]) hd c χ d h₀ hu

private theorem shield (hw : m.w = A.mass + C.mass)
    {U : Pattern (TimeGroup q.G)} (hc : Caps A C U.toProfile) :
    L.wires.Shield (U.pull h.π) (L.compareOp i p) :=
  fun x y e => (upper h good sh cp wa hw.ge hc x y e).inversePole (fun _ => le_rfl)
    (by rw [h.into.source, h.onto.target, hw, add_sub_cancel_right])

private theorem conclude : h.Outcome where
  source := h.into.source
  target := h.onto.target
  shift := sh h
  lower := lower h sh cp
  separate := separate h good sh cp wa
  upper hw := upper h good sh cp wa hw
  shield hw := shield h good sh cp wa hw
  denom hw _ hc u := ⟨⟨u.cutoff.pull h.π (projOfLE_surjective h.below), u.smooth.comp_map h.π⟩,
    .inl ⟨_, _, _, _, hw, _, _, h, rfl⟩, shield h good sh cp wa hw hc⟩

end Provides

public theorem millLaws [RankQuotients.{0}] [Arith.ChamberGrade]
    (good : ∀ v, (B.compact v).canSpec.Good)
    (sh : L.MillShift) (cp : CompactInvoice L) (wa : WanderingInvoice L) :
    L.MillLaws :=
  ⟨fun h => Provides.conclude h good sh cp wa⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill
