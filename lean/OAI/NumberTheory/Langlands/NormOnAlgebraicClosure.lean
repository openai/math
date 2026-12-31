module

public import OAI.NumberTheory.Langlands.GaloisBasic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import OAI.ArithmeticGeometry.Langlands.Sen.Completion

/-!
# Extending the norm to the chosen algebraic closure

We work over any complete normed field with the property `AlgClosure.HasVal`:
there exists an absolute value on the algebraic closure extending the given
norm. We prove this here for nonarchimedean fields. It will also be available
for local fields in general.

Over complete fields the extension is unique in the sense that any two
normed fields over the base satisfy isometry on algebraic elements. In
particular we obtain an isometric and continuous action of the Galois group.

To speed up definitional equality checks we hide the chosen norm within an
opaque constant.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

section Intermediate

variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [Algebra K L]

public instance [NormSMulClass K L] (E : IntermediateField K L) :
    NormSMulClass K E :=
  ⟨fun c x ↦ norm_smul c (x : L)⟩

/-- Intermediate fields inherit nontriviality from the base field. -/
public instance [NormSMulClass K L] (E : IntermediateField K L) :
    NontriviallyNormedField E where
  non_trivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := K)
    exact ⟨x • (1 : E), by rwa [norm_smul, norm_one, mul_one]⟩

end Intermediate

public instance (priority := 100) {K L X : Type*} [Field K] [NormedField L] [Algebra K L]
    (E : IntermediateField K L) [Norm X] [SMul L X] [NormSMulClass L X] :
    NormSMulClass E X :=
  ⟨fun c x ↦ norm_smul (c : L) x⟩

namespace AlgClosure

variable (K : Type) [NontriviallyNormedField K]

/-- The norm extends to an absolute value on the algebraic closure. -/
public class HasVal : Prop where
  exists_abs : ∃ v : AbsoluteValue (AlgClosure K) ℝ, ∀ x, v (algebraMap K _ x) = ‖x‖

public instance [CompleteSpace K] [IsUltrametricDist K] : HasVal K := by
  let := spectralNorm.normedField K (AlgClosure K)
  exact ⟨NormedField.toAbsoluteValue _, fun x ↦ spectralNorm_extends x⟩

variable [HasVal K]

public opaque chosenNorm :
    { v : AbsoluteValue (AlgClosure K) ℝ // ∀ x, v (algebraMap K _ x) = ‖x‖ } :=
  ⟨HasVal.exists_abs.choose, HasVal.exists_abs.choose_spec⟩

public instance : NontriviallyNormedField (AlgClosure K) := {
  (chosenNorm K).1.toNormedField with
  non_trivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := K)
    exact ⟨algebraMap K _ x, show 1 < (chosenNorm K).1 _ by rwa [(chosenNorm K).2]⟩ }

public instance : NormedAlgebra K (AlgClosure K) where
  norm_smul_le x y := by
    rw [Algebra.smul_def, norm_mul]
    exact le_of_eq (congrArg (· * ‖y‖) ((chosenNorm K).2 x))

public instance [IsUltrametricDist K] : IsUltrametricDist (AlgClosure K) :=
  IsUltrametricDist.of_normedAlgebra K

end AlgClosure

section Isometry

variable {K E F : Type*} [NontriviallyNormedField K] [CompleteSpace K]
variable [NormedField E] [Algebra K E] [NormSMulClass K E]
variable [NormedField F] [Algebra K F] [NormSMulClass K F]

private theorem finite_le [FiniteDimensional K E] (f : E →ₐ[K] F) (x : E) :
    ‖f x‖ ≤ ‖x‖ := by
  classical
  let : NormedSpace K E := { norm_smul_le := fun _ _ ↦ (norm_smul _ _).le }
  let : NormedSpace K F := { norm_smul_le := fun _ _ ↦ (norm_smul _ _).le }
  let g := LinearMap.toContinuousLinearMap f.toLinearMap
  by_cases hx : x = 0
  · simp [hx]
  have xpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖g‖ ((one_lt_div xpos).mpr h)
  rw [div_pow, lt_div_iff₀ (pow_pos xpos n), ← norm_pow, ← norm_pow, ← map_pow] at hn
  exact hn.not_ge (g.le_opNorm _)

private theorem finite_eq [FiniteDimensional K E] (f : E →ₐ[K] F) (x : E) :
    ‖f x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hfx : 0 < ‖f x‖ := norm_pos_iff.mpr ((map_ne_zero f).mpr hx)
  refine (finite_le f x).antisymm ?_
  have := finite_le f x⁻¹
  rwa [map_inv₀, norm_inv, norm_inv, inv_le_inv₀ hfx (norm_pos_iff.mpr hx)] at this

open IntermediateField in
/-- Algebraic elements over a complete normed field have the same norm in any
norm-preserving extension. -/
public theorem norm_apply_of_isAlgebraic (f : E →ₐ[K] F) (x : E) (hx : IsAlgebraic K x) :
    ‖f x‖ = ‖x‖ := by
  have := adjoin.finiteDimensional hx.isIntegral
  exact finite_eq (f.comp K⟮x⟯.val) (AdjoinSimple.gen K x)

public theorem isometry_of_isAlgebraic [Algebra.IsAlgebraic K E] (f : E →ₐ[K] F) :
    Isometry f :=
  AddMonoidHomClass.isometry_of_norm f
    (fun x ↦ norm_apply_of_isAlgebraic f x (Algebra.IsAlgebraic.isAlgebraic _))

end Isometry

variable (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [AlgClosure.HasVal K]

public instance : IsIsometricSMul (AbsGal K) (AlgClosure K) :=
  ⟨fun g ↦ isometry_of_isAlgebraic g.toAlgHom⟩

public instance : ContinuousSMul (AbsGal K) (AlgClosure K) := by
  refine Sen.continuousSMul_of_denseRange denseRange_id ?_
  intro x
  rw [continuous_iff_continuousAt]
  intro g
  refine (continuousAt_const (y := g • x)).congr ?_
  have ho := stabilizer_isOpen_of_isIntegral (K := K) x
  have hmem : g⁻¹ * g ∈ MulAction.stabilizer (AbsGal K) x := by
    rw [inv_mul_cancel]
    exact (MulAction.stabilizer (AbsGal K) x).one_mem
  filter_upwards [(continuous_const.mul continuous_id).continuousAt
    (ho.mem_nhds hmem)] with g' hg'
  change g⁻¹ * g' ∈ MulAction.stabilizer (AbsGal K) x at hg'
  rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at hg'
  exact hg'.symm

end OAI.NumberTheory.Langlands
