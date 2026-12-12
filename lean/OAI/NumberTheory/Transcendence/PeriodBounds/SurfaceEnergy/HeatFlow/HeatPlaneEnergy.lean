module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SymmetricFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DifferentialData

/-!
# Plane cost toolkit
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

/-- Tools on a plane open set with designated compactum. -/
structure Mat (U K : Set ℂ) : Prop where
  op : IsOpen U
  cp : IsCompact K
  sub : K ⊆ U

section
variable {X : Type*} [MetricSpace X]

structure LocalCostLaws (B : Form X) : Prop where
  eq {U : Set ℂ} {f g : ℂ → X} : IsOpen U → LocallyLipschitzOn U f → EqOn f g U →
    B.cost f =ᵐ[volume.restrict U] B.cost g
  integr {U K} (hm : Mat U K) {f : ℂ → X} (hf : LocallyLipschitzOn U f) :
    IntegrableOn (B.cost f) K
  sign {U K} (hm : Mat U K) {f : ℂ → X} (hf : LocallyLipschitzOn U f) :
    ∀ᵐ z ∂volume.restrict K, 0 ≤ B.cost f z

@[expose]
def pay (B : Form X) (K : Set ℂ) (f : ℂ → X) := ∫ z in K, B.cost f z

lemma integratedCost_ofReal {B : Form X} (hb : LocalCostLaws B) {U K} (hm : Mat U K) {f : ℂ → X}
    (hf : LocallyLipschitzOn U f) :
    ENNReal.ofReal (pay B K f) = ∫⁻ z in K, ENNReal.ofReal (B.cost f z) :=
  ofReal_integral_eq_lintegral_ofReal (hb.integr hm hf) (hb.sign hm hf)

lemma LocalCostLaws.pay_mono {B : Form X} (hb : LocalCostLaws B) {U K} (hm : Mat U K) {f g : ℂ → X}
    (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g)
    {V L} (hn : Mat V L) (hvu : V ⊆ U) (hlk : L ⊆ K) (he : EqOn f g V) :
    pay B L f ≤ pay B K g := by
  unfold pay
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hn.sub
    (hb.eq hn.op (hf.mono hvu) he))]
  exact setIntegral_mono_set (hb.integr hm hg) (hb.sign hm hg) (Eventually.of_forall hlk)

lemma gap_loc {U} {f g : ℂ → X}
    (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g) :
    LocallyLipschitzOn U (FieldRecovery.gap f g) := by
  rw [locallyLipschitzOn_iff_restrict]
  exact (LipschitzWith.dist (α := X)).locallyLipschitz.comp (hf.restrict.prodMk hg.restrict)

end

class Rope : Prop where
  join {X : Type u} [MetricSpace X] [Space X] {U} {f g : ℂ → X}
      (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g)
      {t} (ht : LocallyLipschitzOn U t) (hu : IsOpen U) :
    LocallyLipschitzOn U (FieldRecovery.meet f g t)

namespace Mat
variable {U K} (alg : MetricVelocity.Foundations.{0,0}) (hm : Mat U K) {f : ℂ → ℝ}
include alg hm

lemma dir_int (hf : LocallyLipschitzOn U f) : IntegrableOn (dirichlet 1 f) K := by
  let := alg.real_space
  exact (alg.integrable_compact hm.op hm.cp hm.sub (alg.standard U) hf).1

lemma dir_ae (hf : LocallyLipschitzOn U f) : ∀ᵐ z ∂volume.restrict K,
    DifferentiableAt ℝ f z ∧ dirichlet 1 f z = ‖fderiv ℝ f z‖ ^ 2 / 2 :=
  ae_restrict_of_ae_restrict_of_subset hm.sub (alg.standard_real (by rw [hm.op.interior_eq]) hf)

lemma energy_sign (hf : LocallyLipschitzOn U f) : 0 ≤ energy 1 f K := by
  apply integral_nonneg_of_ae
  filter_upwards [hm.dir_ae alg hf] with z hz
  rw [hz.2]
  positivity

end Mat

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
