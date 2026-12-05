module

public import OAI.Yamabe.Gauge.LieGroupData
import OAI.Yamabe.Gauge.GroupSmoothness
import OAI.Yamabe.Gauge.MatrixNeighborhood
public import OAI.Yamabe.Manifolds.Lie.Exponential

namespace OAI

/-!
# The Sobolev gauge group as a Lie group

See `OAI.Yamabe.Gauge.GaugeEvaluation` for e.g. mixed regularity.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Gauge.SobolevGaugeGroup
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Sobolev
open Filter Topology
open scoped Yamabe.NormedInstances

sobDomain X
variable [CompactSpace X] (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] (m : ℕ) [HighOrder m]

/-- Smooth group operations and exponential coordinates for Sobolev gauges. -/
theorem sound : LieGroupLaws B m :=
  letI := MatrixModel.nonempty_tube
  MatrixModel.cert B m

instance : Group (SobolevGaugeGroup B m) where
  one := mk _ (sound B m).one
  mul g h := mk _ ((sound B m).mul g h)
  inv g := mk _ ((sound B m).inv g)
  mul_assoc _ _ _ := val_injective (mul_assoc _ _ _)
  one_mul g := val_injective (one_mul g.val)
  mul_one g := val_injective (mul_one g.val)
  inv_mul_cancel g := val_injective (inv_mul_cancel g.val)

instance : SmoothGroup (SobolevGaugeGroup B m) where
  smooth_mul := (sound B m).smooth_mul
  smooth_inv := (sound B m).smooth_inv

@[reducible] instance : LieGroup (SobolevGaugeGroup B m) :=
  LieGroup.of {
    toUnparameterized := inferInstance
    toSmoothGroup := inferInstance
    Lie := B.gaugeAlgebraBundle.SobolevSections m
    exp := fun ξ => mk _ ((sound B m).exp ξ)
    log := logField
    smooth_exp := (sound B m).smooth_exp
    smoothAt_log := (sound B m).smoothAt_log
    log_exp_eventually := (sound B m).log_exp
    exp_log_eventually := (sound B m).exp_log
    exp_add_smul := by
      intro s t ξ
      apply ext
      intro x
      have hs (a : ℝ) : (0, (a • ξ) x) = a • ((0, ξ x) : Lie SpinGaugeGroup) :=
        Prod.ext (smul_zero a).symm rfl
      change Lie.exp SpinGaugeGroup (0, ((s + t) • ξ) x) =
        Lie.exp SpinGaugeGroup (0, (s • ξ) x) * Lie.exp SpinGaugeGroup (0, (t • ξ) x)
      rw [hs, hs, hs, Lie.exp_add_smul]
  }

theorem isClosedEmbedding_matrix :
    IsClosedEmbedding (matrix : SobolevGaugeGroup B m → _) := (sound B m).matrix_closed

theorem matrix_injective : Function.Injective (matrix : SobolevGaugeGroup B m → _) :=
  (isClosedEmbedding_matrix B m).injective

instance : TopologicalSpace.MetrizableSpace (SobolevGaugeGroup B m) :=
  (isClosedEmbedding_matrix B m).isEmbedding.metrizableSpace

instance : SecondCountableTopology (SobolevGaugeGroup B m) := (sound B m).second

variable {B m}

@[simp] theorem val_one : (1 : SobolevGaugeGroup B m).val = 1 := rfl
@[simp] theorem val_mul (g h : SobolevGaugeGroup B m) : (g * h).val = g.val * h.val := rfl
@[simp] theorem val_inv (g : SobolevGaugeGroup B m) : (g⁻¹).val = g.val⁻¹ := rfl

@[simp] theorem exp_val (ξ : Lie (SobolevGaugeGroup B m)) (x : X) :
    (Lie.exp (SobolevGaugeGroup B m) ξ) x = Lie.exp SpinGaugeGroup (0, ξ x) := rfl

/-- Evaluation homomorphism. -/
def eval (x : X) : SobolevGaugeGroup B m →G SpinGaugeGroup where
  toFun g := g x
  map_one' := rfl
  map_mul' _ _ := rfl
  smooth' := (sound B m).smooth_eval x

@[simp] theorem eval_apply (x : X) (g : SobolevGaugeGroup B m) : eval x g = g x := rfl

@[simp] theorem dLie_eval (x : X) (ξ : Lie (SobolevGaugeGroup B m)) :
    (eval (B := B) (m := m) x).dLie ξ = (0, ξ x) := by
  rw [(eval (B := B) (m := m) x).dLie_unique
    ((ContinuousLinearMap.inr ℝ (Lie Spin4) GaugeAlgebra).comp (HilbertSections.eval x)) (fun _ => rfl)]
  rfl

@[jet] theorem smoothWithin_eval {T : Type*} [TopologicalSpace T] [Space T] {n : ℕ∞}
    {f : T → SobolevGaugeGroup B m} {s : Set T} {t : T} (hf : SmoothWithin n f s t) (x : X) :
    SmoothWithin n (fun t => f t x) s t :=
  ((eval (B := B) (m := m) x).smooth.of_le le_top).comp_smoothWithin hf

variable (B m)

/-- Pack a raw field; identity if membership fails. -/
def pack (u : X → SpinGaugeGroup) : SobolevGaugeGroup B m := by
  classical
  exact if h : SobolevGauge B m u then mk u h else 1

variable {B m}

theorem val_pack {u : X → SpinGaugeGroup} (hu : SobolevGauge B m u) :
    (pack B m u).val = u := by
  classical
  simp only [pack, dite_eq_left hu, val_mk]

@[simp] theorem pack_val (g : SobolevGaugeGroup B m) : pack B m g.val = g :=
  val_injective (val_pack g.property)

end Yamabe.Gauge.SobolevGaugeGroup

end

end

end OAI
