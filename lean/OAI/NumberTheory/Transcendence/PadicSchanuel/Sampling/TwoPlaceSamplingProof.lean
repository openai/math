module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.TwoPlaceSampling
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.LaurentCost
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Uniformity
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.Uniformity
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.OperatorNormTails
import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.LocalMarkovBounds
import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.Norm

/-!
# Constructing the two-place sampling bounds

Apply the finite row estimates to the archimedean and p-adic local costs,
using their common Laurent-matrix cost. Logarithmic tail estimates give
uniform control after discarding exceptional sets.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Presentation Spectrum Places PlaceComparison
open Power Filter Classical

section

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup] {u : LocalPriceExtension p} {μ : ProductFormula.Law p} {v : Profile}
  {t T : ℝ} {J X : Type} [Fintype J] [Fintype X] {q : J → ℝ} (m : Power μ u v J q)

private def marketArch (b : JointMean μ.toLaw v t) (hu : TensorBound.Uniform) :
    RowCostModel J μ.toLaw t (expectationSpace b) (ComplexPhase (fun k => q k / t)) where
  fee := m.fee
  anti r := m.anti r
  bdd r := m.bdd r
  fee_prod := m.prod
  warm r h x y := Power.warm r h x y.val
  total r x y := reading r x y.val
  tpos := b.tpos
  empty r x y := by simp [reading, Gen.total]
  marginal {B} h hn := (b.project (fun σ => B (.arch σ))).le.trans (arch_le_mean h hn _)
  upper r h x y _ _ ha := m.upper r h x y.radius ha
  lower hr hg h _ hf hw :=
    m.lower _ h b hg hr.card hr.room hr.paid hf (fun x _ hz => hw x ⟨_,hz⟩)
  warm_prod r s h x y := by
    unfold Power.warm
    rw [Row.eval_prod, Gen.fee_prod]
  total_le r h x y :=
    mul_le_mul_of_nonneg_left (Gen.vol_le (r.eval x.σ.toAlgHom.toRingHom y.val)
      ⟨_,x.P,.east⟩ h) (Nat.cast_nonneg _)
  uniform {X} _ _ {r} _ _ _ hr := by
    obtain ⟨B,hB,hB0,h⟩ := bill b (fun k => q k / t) r
    refine ⟨B,hB,hB0,fun K _ => (hu r.portLayout X t K b.tpos).mono ?_⟩
    intro i hi x y hK
    let g := r.eval x.σ.toAlgHom.toRingHom y.val
    let s := LogSVD.choose _ g.surj
    refine hi ⟨_,x.P,.east⟩ rfl g rfl s (fun j => ?_) _ _ (hr.small ..)
    obtain ⟨hm,_,e,hn⟩ := h x y
    exact (s.abs_pitch_le hm e hn j).trans hK

private lemma warmₚ_eq (r : Row J X) (h) (x : PadicSample u v t) z :
    warmₚ r h x z = (r.eval x.π z).feeₚ ⟨_,x.P,.east⟩ h := rfl

private lemma read_le (r : Row J X) (h) (x : PadicSample u v t) z :
    readingₚ r x z ≤ Fintype.card X * warmₚ r h x z := by
  rw [warmₚ_eq]
  exact mul_le_mul_of_nonneg_left (Gen.vol_leₚ (r.eval x.π z) ⟨_,x.P,.east⟩ h)
    (Nat.cast_nonneg _)

private def marketPaid (b : PadicJointMean μ u v t) (hu : OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound.UniformVolumeBound) :
    RowCostModel J μ.toLaw t (padicExpectationSpace b) (PadicPhase u (fun k => q k / t)) where
  fee := m.fee
  anti r := m.anti r
  bdd r := m.bdd r
  fee_prod := m.prod
  warm r h x y := Power.warmₚ r h x y.val
  total r x y := readingₚ r x y.val
  tpos := b.tpos
  empty r x y := by simp [readingₚ]
  marginal {B} h hn := (b.project (fun σ => B (ProductFormula.padicPlace σ))).le.trans (paid_le_mean h hn _)
  upper r h x y _ _ ha := m.upperₚ r h x y.radius ha
  lower hr hg h _ hf hw :=
    m.lowerₚ _ h b hg hr.card hr.room hr.paid hf (fun x _ hz he => hw x ⟨_,hz,he⟩)
  warm_prod r s h x y := by
    rw [warmₚ_eq, warmₚ_eq, warmₚ_eq, Row.eval_prod, Gen.fee_prodₚ]
  total_le r h x y := read_le ..
  uniform {X} _ _ {r} _ _ _ hr := by
    obtain ⟨B,hB,hB0,h⟩ := billₚ b (fun k => q k / t) r
    refine ⟨B,hB,hB0,fun K _ => (hu r.portLayout X t K b.tpos).mono ?_⟩
    intro i hi x y hK
    let g := r.eval x.π y.val
    let s := ValuedSVD.choose _ g.surj
    refine hi ⟨_,x.P,.east⟩ rfl g rfl s (fun j => ?_) _ _ (hr.small ..)
    obtain ⟨hm,_,e,hn⟩ := h x y
    exact (s.abs_pitch_le hm.le e hn.le j).trans hK

include m in
private lemma nonemptyLot (b : JointMean μ.toLaw v t) (bp : PadicJointMean μ u v T)
    {g : ℝ} (hg : 0 < g)
    (hu : TensorBound.Uniform) (hu' : OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound.UniformVolumeBound) :
    Nonempty (TwoPlaceBounds b bp (fun k => q k / t) (fun k => q k / T) g) := by
  let A := marketArch m b hu
  let P := marketPaid m bp hu'
  refine ⟨P.target, A.bounds hg, P.bounds hg, fun hr _ hε => A.hasFailureBound hr hg hε,
    fun hr _ hε => P.hasFailureBound hr hg hε, ?_⟩
  intro Y _ r x z hz a _ hp
  cases isEmpty_or_nonempty Y
  · simp [RowCostModel.target, readingₚ]
  apply ge_of_tendsto' ((P.tendsto_target r).add_const _)
  intro h
  apply (read_le r h x z).trans
  rw [mul_comm (T*a), ← mul_add]
  exact mul_le_mul_of_nonneg_left (m.upperₚ r h x hz hp) (Nat.cast_nonneg _)

end

public theorem HasTwoPlaceBounds.of_commonLaurentCost
    (power : HasCommonLaurentCost) (hu : TensorBound.Uniform) [UniformVolumeTheory] :
    HasTwoPlaceBounds := by
  intro p _ _ u v μ hv hc hs J _ t T b bp w wp g hw hg
  let q := fun k => t * w k
  have ew : w = fun k => q k / t := funext fun _ => (eq_div_iff b.tpos.ne').mpr (mul_comm ..)
  have ep : wp = fun k => q k / T := funext fun k =>
    (eq_div_iff bp.tpos.ne').mpr ((mul_comm ..).trans (hw k).symm)
  rw [ew, ep]
  obtain ⟨m⟩ := power p μ u v hv hc hs J q
  exact nonemptyLot m b bp hg hu UniformVolumeTheory.uniform

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling
