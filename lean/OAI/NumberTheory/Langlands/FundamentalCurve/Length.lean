module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeMap
import OAI.NumberTheory.Langlands.GaugeAverage
import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.GaugeIneq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Compact-place torsion degree

And a lemma from fc:contact about transverse detection by wandering points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open _root_.MeasureTheory Set ArithmeticIntersections Arith
open scoped ENNReal Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  (L : T.Level) (v : Option Nat.Primes)

def compactLength (X : L.H.C) : ℝ :=
  (B.compact v).total ((L.horiz false).realize.c X)

private theorem tors {R S : Arith} (i : AddMap R S) (X : R.C) [h : IsTorsion X] :
    IsTorsion (i.c X) := ⟨(i.g.map_isZero h.zero).of_iso (i.fiber.app X)⟩

attribute [local instance] tors

section size

variable [TotalKit B.R]

theorem isBoundedSize_compactLength : IsBoundedSize (L.compactLength v) :=
  (B.compact v).isBoundedSize_total.compMap (L.horiz false).realize.toMap

variable [HaveCompact] [B.Valid]

theorem summable_compactLength (X : L.H.C) [IsTorsion X] :
    Summable (L.compactLength · X) := by
  exact summable_total (HaveCompact.coprime B) ((L.horiz false).realize.c X)

theorem isBoundedSize_sub_compactLength :
    IsBoundedSize (fun X => L.H.deg X - ∑' v, L.compactLength v X) := by
  have h := (isBoundedSize_residual (HaveCompact.coprime B)).compMap
    (L.horiz false).realize.toMap
  refine Eq.mp (congrArg IsBoundedSize (funext fun X => ?_)) h
  exact congrArg (· - ∑' v, L.compactLength v X) ((L.horiz false).realize.deg_eq X)

theorem tsum_compactLength_le (X : L.H.C) [IsTorsion X] :
    ∑' v, L.compactLength v X ≤ L.H.deg X :=
  sub_nonneg.mp (L.isBoundedSize_sub_compactLength.nonneg X)

end size

namespace CompactPt

variable {L} (x : L.CompactPt)

theorem trace_nonneg (X) (t) : 0 ≤ x.trace X t := x.eval.trace_nonneg ..

theorem loss_eq (X) : x.loss X = ⨆ t, ENNReal.ofReal (x.trace X t) := rfl

theorem trace_le_loss (X) (t) : ENNReal.ofReal (x.trace X t) ≤ x.loss X :=
  x.eval.trace_le_loss ..

theorem Done.loss {x : L.CompactPt} {X t} (h : x.Done X t) :
    x.loss X = ENNReal.ofReal (x.trace X t) := Place.Eval.Done.loss h

variable [L.CompactLaws]

theorem lowerSemicontinuous_loss (X) :
    LowerSemicontinuous (fun x : L.CompactPt => x.loss X) := by
  simp_rw [loss_eq]
  exact lowerSemicontinuous_iSup fun t =>
    (ENNReal.continuous_ofReal.comp ((L.continuous_trace X).comp (continuous_id.prodMk continuous_const))).lowerSemicontinuous

theorem loss_translate (z : L.Z) (X) :
    x.loss ((L.D.translate false z).c X) =
    ENNReal.ofReal z.scale * (z • x).loss X := by
  rw [loss_eq, loss_eq, ENNReal.mul_iSup]
  have h : Function.Surjective (z.scale * ·) := fun t =>
    ⟨_, mul_div_cancel₀ _ z.scale_ne_zero⟩
  rw [← h.iSup_comp]
  simp_rw [x.trace_translate, ENNReal.ofReal_mul z.scale_pos.le]

section short

open Topology Filter

variable [SlopeKit B.R]

omit [L.CompactLaws] in
theorem antitoneOn_trace_div (X) :
    AntitoneOn (fun t => x.trace X t / t) (Ioi 0) := by
  rintro s (hs : 0 < s) t (ht : 0 < t) hst
  rw [div_le_div_iff₀ ht hs]
  have h₁ : x.trace X t - x.trace X s ≤ x.slope X s * (t-s) :=
    (x.eval.trace_sub_bounds _ hs.le hst).2
  have h₂ : x.slope X s * s ≤ x.trace X s :=
    (x.eval.trace_bounds _ hs.le).1
  linarith [mul_le_mul_of_nonneg_right h₁ hs.le,
    mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hst)]

theorem trace_div_bounds (X) {t : ℝ} (ht : 0 < t) :
    x.trace X t / t ∈ Icc (L.H.rk X) (x.point X) := by
  constructor
  · rw [le_div_iff₀ ht, trace]
    let i := (L.horiz false).realize
    have hr : B.R.rk (i.c X) = L.H.rk X :=
      (B.R.rank_iso (i.fiber.app X)).trans (i.rank_eq _)
    have he := x.eval.trace_ker ht.le (i.c X)
    rw [sub_zero, hr] at he
    exact (le_add_of_nonneg_left (x.eval.len_nonneg _)).trans_eq he.symm
  · rw [div_le_iff₀ ht, ← x.slope_zero]
    exact (x.eval.trace_bounds _ ht.le).2

theorem tendsto_trace_div (X) : Tendsto (fun t => x.trace X t / t)
    (𝓝[>] 0) (𝓝 (x.point X)) := by
  rw [← x.slope_zero]
  exact x.eval.tendsto_trace_div _

theorem tendsto_trace_div' {A : Type*} {l : Filter A} {f : A → L.CompactPt} {t : A → ℝ}
    {x : L.CompactPt} (hf : Tendsto f l (𝓝 x)) (ht : Tendsto t l (𝓝[>] 0)) (X) :
    Tendsto (fun a => (f a).trace X (t a) / t a) l (𝓝 (x.point X)) := by
  apply tendsto_order.2
  constructor
  · intro r hr
    have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    obtain ⟨s,hs,h⟩ := (hp.and
      ((x.tendsto_trace_div X).eventually (lt_mem_nhds hr))).exists
    have c : Continuous fun y : L.CompactPt => y.trace X s / s :=
      ((L.continuous_trace X).comp (continuous_id.prodMk continuous_const)).div_const _
    filter_upwards [hf.eventually (c.continuousAt.eventually (lt_mem_nhds h)),
      ht.eventually (Ioc_mem_nhdsGT (show 0 < s from hs))] with a ha hta
    exact ha.trans_le ((f a).antitoneOn_trace_div X hta.1 hs hta.2)
  · intro r hr
    have c : Continuous fun y : L.CompactPt => y.point X :=
      (Point.continuous_apply X).comp continuous_point
    filter_upwards [hf.eventually (c.continuousAt.eventually (gt_mem_nhds hr)),
      ht.eventually self_mem_nhdsWithin] with a ha hta
    exact ((f a).trace_div_bounds X hta).2.trans_lt ha

end short

end CompactPt

theorem loss_compactPt [L.CompactLaws] (e) (X) :
    (L.compactPt v e).loss X = e.loss ((L.horiz false).realize.c X) := by
  simp_rw [CompactPt.loss_eq, L.trace_compactPt]
  rfl

theorem slope_compactPt [L.CompactLaws] (e) (X) (t) :
    (L.compactPt v e).slope X t = e.slope ((L.horiz false).realize.c X) t := by
  exact congrArg (fun f => derivWithin f (Ioi (max t 0)) (max t 0))
    (funext (L.trace_compactPt v e X))

section law

variable [HaveCompact] [B.Valid] [T.Valid] [TotalOnKit B.R]

theorem lintegral_loss (X) [IsTorsion X] :
    (∫⁻ x, x.loss X ∂(L.compactLaw v)) = ENNReal.ofReal (L.compactLength v X) := by
  rw [L.compactLaw_eq_map, lintegral_map (CompactPt.lowerSemicontinuous_loss X).measurable
    (L.continuous_compactPt v).measurable]
  simp_rw [L.loss_compactPt]
  rw [compactLength, ← (B.compact v).totalOn_univ,
    ← (B.compact v).lintegral_loss, HaveCompact.weight, ENNReal.ofReal_one, one_mul,
    setLIntegral_univ]

theorem compactLength_translate (z : L.Z) (X) [IsTorsion X] :
    L.compactLength v ((L.D.translate false z).c X) = z.scale * L.compactLength v X := by
  apply (ENNReal.ofReal_eq_ofReal_iff
    ((L.isBoundedSize_compactLength _).nonneg _)
    (mul_nonneg z.scale_pos.le ((L.isBoundedSize_compactLength _).nonneg _))).mp
  rw [ENNReal.ofReal_mul z.scale_pos.le, ← L.lintegral_loss, ← L.lintegral_loss]
  simp_rw [CompactPt.loss_translate]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_map (CompactPt.lowerSemicontinuous_loss X).measurable
      (show Measurable (fun x : L.CompactPt => z • x) from
        (show Continuous _ by fun_prop).measurable),
    map_compactLaw_smul]

end law

section residual

variable [HavePointCore] [L.CompactLaws] [SlopeTensor B.R]

/-- If a torsion square has positive residual, the original object has
positive point rank on some wandering orbit.
It suffices to know residual bounded by degree minus each compact length. -/
theorem exists_wandering_of_tensor_pos
    {r : L.H.C → ℝ} (hr : IsTorsionSize r)
    (hr' : ∀ v X [IsTorsion X], r X ≤ L.H.deg X - L.compactLength v X)
    {X} [IsTorsion X] (hX : 0 < r (X ⊗ₒ X)) :
    ∃ x : L.Pt, ¬ IsCompact (MulAction.orbit L.Z x) ∧ 0 < x X := by
  have hrX : 0 < r X := (hr.nonneg X).lt_of_ne (fun h =>
    hX.ne' (hr.tensor_eq_zero h.symm _))
  obtain ⟨p,hp,hle⟩ := Point.exists_ratio_le hr X hrX X
  have hpx := lt_of_lt_of_le (show 0 < Point.ratio r X X from div_pos hX hrX) hle
  let x : L.Pt := ⟨p, fun hg => hpx.ne' ((hg X).trans (IsTorsion.rk_eq _))⟩
  refine ⟨x, fun hc => ?_, hpx⟩
  let y : L.CompactPt := ⟨x,hc⟩
  obtain ⟨g,hg⟩ := L.tight y.label zero_lt_one one_lt_two
  have hz : r g.U.quot = 0 := le_antisymm
    ((hr' y.label _).trans_eq (sub_eq_zero.mpr
      (hg.spends.trans ((L.horiz false).realize.deg_eq _)).symm))
    (hr.nonneg _)
  have hpz : y.point g.U.quot = 0 :=
    Point.ratioSet_eq_coord hp _ _ (fun N _ _ => by
      rw [Point.ratio, hr.tensor_eq_zero hz, zero_div])
  rw [← y.slope_zero, CompactPt.slope,
    (hg.between y.eval).slope_quot (L.horiz false).realize.rank_eq le_rfl zero_lt_one] at hpz
  exact g.pos.ne' hpz

end residual

section

variable [HaveCompact] [B.Valid] [TotalKit B.R]

theorem residual_le_sub_compactLength (X) [IsTorsion X] :
    L.H.deg X - (∑' w, L.compactLength w X) ≤ L.H.deg X - L.compactLength v X :=
  sub_le_sub_left ((L.summable_compactLength X).le_tsum v fun _ _ =>
    (L.isBoundedSize_compactLength _).nonneg X) _

variable [T.Valid] [HavePointCore] [SlopeTensor B.R]

theorem exists_wandering_of_residual_pos {X} [IsTorsion X]
    (hX : 0 < L.H.deg (X ⊗ₒ X) - ∑' w, L.compactLength w (X ⊗ₒ X)) :
    ∃ x : L.Pt, ¬ IsCompact (MulAction.orbit L.Z x) ∧ 0 < x X :=
  L.exists_wandering_of_tensor_pos L.isBoundedSize_sub_compactLength.toIsTorsionSize
    (fun v X _ => L.residual_le_sub_compactLength v X) hX

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

/-- Torsion of zero residual vanishes in wandering specialization. -/
class HaveResidual : Prop extends HaveCompact where
  vanish {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid] {L : T.Level}
    {X : L.H.C} [IsTorsion X]
    (h : L.H.deg X = ∑' v, L.compactLength v X)
    {x : L.Pt} (hx : ¬ IsCompact (MulAction.orbit L.Z x)) : x X = 0

end OAI.NumberTheory.Langlands.FundamentalCurve
