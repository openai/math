module

public import OAI.NumberTheory.Langlands.TimeMode.Mode
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.Analysis.Langlands.Frobenius
import OAI.NumberTheory.Langlands.CompactFourierBasic

/-!
# The real matrix algebra of a time mode

P2 §44 alignment. We use the **left** representation `p.ρ`, with
negative sign in the time exponential. Thus integrals over a right-translated
profile acquire a factor `p.S` on the right.
-/

@[expose] public section
noncomputable section

open scoped Matrix OAI.Analysis.Langlands.Frobenius

namespace OAI.NumberTheory.Langlands.TimeMode

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] (p : TimeMode G)

abbrev Mat := Matrix (Fin p.dim) (Fin p.dim) ℂ

theorem ρ_inv (z : TimeGroup G) : p.ρ z⁻¹ = star (p.ρ z) := p.urep.ρ_inv z

theorem continuous_ρ : Continuous p.ρ := p.urep.continuous_ρ

theorem norm_ρ (z : TimeGroup G) : ‖p.ρ z‖ = √(p.dim : ℝ) :=
  p.urep.frobenius_ρ z

/-- Real matrix algebra. -/
def alg : StarSubalgebra ℝ p.Mat where
  toSubalgebra :=
    (Submodule.span ℝ (Set.range p.ρ)).toSubalgebra (Submodule.subset_span ⟨1, map_one _⟩) (by
      intro x y hx hy
      induction hx, hy using Submodule.span_induction₂ with
      | mem_mem x y hx hy =>
        obtain ⟨z, rfl⟩ := hx
        obtain ⟨w, rfl⟩ := hy
        exact Submodule.subset_span ⟨z * w, map_mul ..⟩
      | zero_left | zero_right => simp
      | add_left _ _ _ _ _ _ ih jh => rw [add_mul]; exact add_mem ih jh
      | add_right _ _ _ _ _ _ ih jh => rw [mul_add]; exact add_mem ih jh
      | smul_left _ _ _ _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ih
      | smul_right _ _ _ _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih)
  star_mem' := by
    change ∀ ⦃x⦄, x ∈ Submodule.span ℝ (Set.range p.ρ) → star x ∈ Submodule.span ℝ (Set.range p.ρ)
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, rfl⟩ := hx
      exact Submodule.subset_span ⟨z⁻¹, ρ_inv ..⟩
    | zero => simp
    | add _ _ _ _ ih jh => rw [star_add]; exact add_mem ih jh
    | smul _ _ _ ih => rw [star_smul]; exact Submodule.smul_mem _ _ ih

lemma alg_eq_span : p.alg.toSubmodule = Submodule.span ℝ (Set.range p.ρ) := rfl

lemma ρ_mem_alg (z) : p.ρ z ∈ p.alg :=
  Submodule.subset_span ⟨z, rfl⟩

/-- Representation twisted by square root scale. -/
def S : TimeGroup G →* p.Mat where
  toFun z := √(scale z) • p.ρ z
  map_one' := by simp
  map_mul' z w := by
    rw [scale_mul, Real.sqrt_mul (scale_pos _).le, map_mul, smul_mul_assoc,
      mul_smul_comm, mul_smul]

theorem S_apply (z) : p.S z = √(scale z) • p.ρ z := rfl

theorem continuous_S : Continuous p.S :=
  continuous_scale.sqrt.smul p.continuous_ρ

theorem S_mem_alg (z) : p.S z ∈ p.alg :=
  p.alg.smul_mem (p.ρ_mem_alg z) _

theorem norm_S (z) : ‖p.S z‖ = √(scale z) * √(p.dim : ℝ) := by
  rw [S_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_ρ]

theorem star_S (z) : star (p.S z) = scale z • p.S z⁻¹ := by
  rw [S_apply, S_apply, star_smul, star_trivial, ρ_inv, scale_inv, Real.sqrt_inv,
    ← mul_smul, ← div_eq_mul_inv]
  congr 1
  exact (eq_div_iff (Real.sqrt_pos.2 (scale_pos z)).ne').2
    (Real.mul_self_sqrt (scale_pos z).le)

end OAI.NumberTheory.Langlands.TimeMode
