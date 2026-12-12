module

public import OAI.NumberTheory.Transcendence.Arith.Gauge.Exact
public import OAI.NumberTheory.Vojta.Geometry.Slope.Determinant

@[expose] public section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

open OAI.NumberTheory.Transcendence.Arith

namespace UltrametricSeminorm

/-- Dummy place system for a single ultrametric field; cf.
`Transcendence.Deep.Vertical.Det` (we do not need its other imports here). -/
structure Spot (K : Type) [Field K] where
  v : AbsoluteValue K ℝ
  hv : IsNonarchimedean v

instance : Gauge.System (Spot K) K where
  abv := Spot.v
  IsArch _ := False
  nonarch s _ := s.hv
  mean _ := 0
  light _ := True

lemma isSeminorm (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) :
    Gauge.IsSeminorm (Spot.mk v hv) p where
  nonneg := p.nonneg
  smul := p.smul
  add_le _ _ := p.nonarch.add_le p.nonneg
  nonarch _ := p.nonarch

lemma Nondegenerate.isGauge {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (hv : IsNonarchimedean v) :
    Gauge.IsGauge (Spot.mk v hv) p :=
  ⟨p.isSeminorm hv, hp⟩

/-- Quotient seminorm along a surjective linear map. -/
def quotient (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) (f : E →ₗ[K] F)
    (hf : Function.Surjective f) : UltrametricSeminorm v F where
  toFun := Gauge.quotient p f
  nonneg' := ((p.isSeminorm hv).quotient hf).nonneg
  smul' := ((p.isSeminorm hv).quotient hf).smul
  add_le' := ((p.isSeminorm hv).quotient hf).nonarch id

section
variable (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) (f : E →ₗ[K] F)
variable (hf : Function.Surjective f)

lemma quotient_le (x : E) : p.quotient hv f hf (f x) ≤ p x :=
  (p.isSeminorm hv).quotient_le f x

lemma le_quotient {y : F} {r : ℝ} (h : ∀ x, f x = y → r ≤ p x) :
    r ≤ p.quotient hv f hf y := Gauge.le_quotient hf h

lemma le_mul_quotient {y : F} {r c : ℝ} (hc : 0 ≤ c) (h : ∀ x, f x = y → r ≤ c * p x) :
    r ≤ c * p.quotient hv f hf y := Gauge.le_mul_quotient hf hc h

lemma quotient_eq_iInf (y : F) :
    p.quotient hv f hf y = ⨅ x : {x // f x = y}, p x := by
  have : Nonempty {x // f x = y} := by
    obtain ⟨x, hx⟩ := hf y
    exact ⟨⟨x, hx⟩⟩
  apply le_antisymm
  · exact le_ciInf fun x => by simpa only [x.property] using p.quotient_le hv f hf x
  · refine p.le_quotient _ _ _ fun x hx => ?_
    apply ciInf_le _ (⟨x, hx⟩ : {x // f x = y})
    exact ⟨0, Set.forall_mem_range.mpr fun _ => p.nonneg _⟩

end

namespace Nondegenerate

variable {p : UltrametricSeminorm v E} (hp : p.Nondegenerate)
include hp

lemma quotient (hv : IsNonarchimedean v) (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    (p.quotient hv f hf).Nondegenerate := ((hp.isGauge hv).quotient hf).bound

lemma exists_lift (hv : IsNonarchimedean v) (f : E →ₗ[K] F) (hf : Function.Surjective f)
    (y : F) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, f x = y ∧ p x ≤ Real.exp ε * p.quotient hv f hf y :=
  (hp.isGauge hv).exists_lift hf y hε

variable [Fintype ι] [DecidableEq ι]

lemma logDet_eq (hv : IsNonarchimedean v) (b : Basis ι K E) :
    Gauge.logDet (Spot.mk v hv) p b = Real.log (p.det b) := by
  let : Nonempty (Basis ι K E) := ⟨b⟩
  apply Real.exp_injective
  rw [Real.exp_log (hp.det_pos hv b), det_def]
  rw [Gauge.logDet, Real.exp_monotone.map_ciInf_of_continuousAt
    Real.continuous_exp.continuousAt ((hp.isGauge hv).bddBelow b)]
  refine iInf_congr fun c => ?_
  have hmul : v (c.det b) * v (b.det c) = 1 := by
    rw [← map_mul, Basis.det_mul_det, Basis.det_self, map_one]
  unfold Gauge.frameCost
  rw [Real.exp_sub, Real.exp_sum, Finset.prod_congr rfl
    (fun i _ => Real.exp_log (hp.pos (c.ne_zero i)))]
  change _ / Real.exp (Real.log (v (b.det c))) = _
  have hpos := v.pos (b.isUnit_det c).ne_zero
  rw [Real.exp_log hpos, div_eq_iff hpos.ne', mul_right_comm, hmul, one_mul]

variable {A : Type} [AddCommGroup A] [Module K A] [Fintype κ] [DecidableEq κ]

lemma log_det_exact (hv : IsNonarchimedean v)
    {i : A →ₗ[K] E} {f : E →ₗ[K] F} (hi : Function.Injective i) (hf : Function.Surjective f)
    {a : Basis ι K A} {b : Basis κ K F} {d : Basis (ι ⊕ κ) K E}
    (hd : Gauge.CompatibleDet i f a b d) :
    Real.log (p.det d) =
      Real.log ((p.comp i).det a) + Real.log ((p.quotient hv f hf).det b) := by
  rw [← hp.logDet_eq hv, ← (hp.comp i hi).logDet_eq hv,
    ← (hp.quotient hv f hf).logDet_eq hv]
  refine le_antisymm ((hp.isGauge hv).logDet_exact_le hd hf) ?_
  have h := (hp.isGauge hv).le_logDet_exact hd hi hf
  rw [Gauge.arch_eq_zero (show ¬ Gauge.IsArch (Spot.mk v hv) from id), mul_zero, add_zero] at h
  exact h

end Nondegenerate
end UltrametricSeminorm

/-- Quotient metric induced along a surjective linear map. -/
def AdelicMetric.quotient {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V} (m : AdelicMetric G E)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) : AdelicMetric G F :=
  fun v => (m v).quotient (G.nonarch v) f hf

end OAI.NumberTheory.Vojta.Geometry
