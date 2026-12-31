module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Scales
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactReadings
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic

/-!
# Finite sets of compact orbits: truncation and exhaustion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Topology
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)


open _root_.MeasureTheory Filter

def part (V : Finset (Option Nat.Primes)) (X : L.H.C) : ℝ :=
  ∑ v ∈ V, L.compactLength v X

def truncated (V : Finset (Option Nat.Primes)) (X : L.H.C) (t : ℝ) : ℝ :=
  ∑ v ∈ V, ∫ x, x.trace X t ∂(L.compactLaw v)

variable [HaveCompact] [B.Valid] (V : Finset (Option Nat.Primes))

section

variable [TotalKit B.R]

theorem part_size : IsBoundedSize (L.part V) where
  nonneg X _ := Finset.sum_nonneg fun v _ => (L.isBoundedSize_compactLength v).nonneg X
  add h := by
    rw [part, part, part, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => (L.isBoundedSize_compactLength v).add h
  tensor A X _ := by
    rw [part, part, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => (L.isBoundedSize_compactLength v).tensor A X
  le_deg X _ := ((L.summable_compactLength X).sum_le_tsum V fun v _ =>
    (L.isBoundedSize_compactLength v).nonneg X).trans (L.tsum_compactLength_le X)

variable {L V} {X Y : L.H.C} [IsTorsion X]

theorem On.epic (h : L.On V X) {f : Mor X Y} (hf : f.Epic) : L.On V Y := by
  have hs := (L.part_size V).compl
  have : IsTorsion Y := IsTorsion.of_epic hf
  exact sub_eq_zero.mp (le_antisymm ((hs.le_of_epic hf).trans_eq (sub_eq_zero.mpr h))
    (hs.nonneg Y))


omit [HaveCompact] [B.Valid] [TotalKit B.R] [IsTorsion X] in
theorem On.scaled (h : L.On V X) (c : ℝ)
    (ht : L.H.deg Y = c * L.H.deg X) (hp : L.part V Y = c * L.part V X) :
    L.On V Y :=
  ht.trans ((congrArg (c * ·) h).trans hp.symm)

end

variable [TotalOnKit B.R] [T.Valid]

omit [TotalOnKit B.R] in
private theorem meas (X t) :
    Measurable fun x : L.CompactPt => x.trace X t :=
  ((L.continuous_trace X).comp (continuous_id.prodMk continuous_const)).measurable

theorem integrable_trace (v) (X) [IsTorsion X] (t) :
    Integrable (fun x => x.trace X t) (L.compactLaw v) := by
  refine ⟨(meas L X t).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun x => x.trace_nonneg ..)).mpr ?_⟩
  exact lt_of_le_of_lt (lintegral_mono fun x => x.trace_le_loss X t)
    (by rw [L.lintegral_loss]; exact ENNReal.ofReal_lt_top)

private theorem int_eq (v X) [IsTorsion X] (t) :
    ENNReal.ofReal (∫ x, x.trace X t ∂(L.compactLaw v)) =
      ∫⁻ x, ENNReal.ofReal (x.trace X t) ∂(L.compactLaw v) :=
  ofReal_integral_eq_lintegral_ofReal (L.integrable_trace v X t)
    (.of_forall fun x => x.trace_nonneg ..)


theorem tendsto_truncated (X) [IsTorsion X] :
    Tendsto (fun n : ℕ => L.truncated V X n) atTop (𝓝 (L.part V X)) := by
  refine tendsto_finsetSum V fun v _ => ?_
  have h : Tendsto (fun n : ℕ => ENNReal.ofReal (∫ x, x.trace X n ∂(L.compactLaw v)))
      atTop (𝓝 (ENNReal.ofReal (L.compactLength v X))) := by
    simp_rw [int_eq, ← L.lintegral_loss]
    refine tendsto_lintegral_of_dominated_convergence (fun x => x.loss X)
      (fun n => (meas L X n).ennreal_ofReal)
      (fun n => .of_forall fun x => x.trace_le_loss X n)
      (by rw [L.lintegral_loss]; exact ENNReal.ofReal_ne_top)
      (.of_forall fun x => ?_)
    rw [x.loss_eq]
    apply Tendsto.comp (g := fun t => ENNReal.ofReal (x.trace X t)) _ tendsto_natCast_atTop_atTop
    exact tendsto_atTop_iSup fun s t h => ENNReal.ofReal_le_ofReal (x.eval.trace_mono _ h)
  have h' := ENNReal.tendsto_toReal ENNReal.ofReal_ne_top |>.comp h
  simp only [Function.comp_def] at h'
  simp_rw [ENNReal.toReal_ofReal (integral_nonneg (fun x : L.CompactPt => x.trace_nonneg X _)),
    ENNReal.toReal_ofReal ((L.isBoundedSize_compactLength v).nonneg X)] at h'
  exact h'


theorem truncated_le_part (X) [IsTorsion X] (t) :
    L.truncated V X t ≤ L.part V X := by
  apply Finset.sum_le_sum
  intro v _
  rw [← ENNReal.ofReal_le_ofReal_iff ((L.isBoundedSize_compactLength v).nonneg X),
    int_eq, ← L.lintegral_loss]
  exact lintegral_mono fun x => x.trace_le_loss X t

theorem truncated_short {X Y Z} [IsTorsion Y]
    {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) (t) :
    L.truncated V Y t ≤ L.truncated V X t + L.truncated V Z t := by
  have : IsTorsion X := IsTorsion.of_monic h.monic
  have : IsTorsion Z := IsTorsion.of_epic h.epic
  unfold truncated
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  rw [← integral_add (L.integrable_trace v _ _) (L.integrable_trace v _ _)]
  exact integral_mono (L.integrable_trace v _ _)
    ((L.integrable_trace v _ _).add (L.integrable_trace v _ _))
    (fun x => x.trace_short h t)

omit [TotalOnKit B.R] in
theorem truncated_eq_mul (X Y) (c t : ℝ)
    (he : ∀ x : L.CompactPt, x.label ∈ V → x.trace X t = c * x.trace Y t) :
    L.truncated V X t = c * L.truncated V Y t := by
  unfold truncated
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [L.ae_compactLaw v] with x hx
  exact he x (hx.symm ▸ hv)


theorem part_eq_mul (X Y) [IsTorsion X] [IsTorsion Y] (c : ℝ)
    (he : ∀ t (x : L.CompactPt), x.label ∈ V → x.trace X t = c * x.trace Y t) :
    L.part V X = c * L.part V Y :=
  tendsto_nhds_unique (L.tendsto_truncated V X)
    (((L.tendsto_truncated V Y).const_mul c).congr
      (fun _ => (L.truncated_eq_mul V X Y c _ (he _)).symm))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
