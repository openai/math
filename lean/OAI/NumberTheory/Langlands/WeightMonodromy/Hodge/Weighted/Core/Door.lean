module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Crate
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Core.Gate

/-!
# The block representation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Matrix

namespace Core

variable {p : ℕ} [Fact p.Prime] (c : Core p)

structure Clear where
  d : ℕ
  β : c.Mat
  mul : β * c.α = (p : c.Mat)^d

variable [NormedAlgebra ℚ_[p] c.K] (C : Crate p c.K)

open _root_.Filter Topology

private theorem decay (x : c.K) :
    ∀ᶠ n : ℕ in atTop, ‖(p ^ n) • x‖ ≤ 1 := by
  have hp : ‖(p : c.K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] c.K), norm_algebraMap,
      norm_one, mul_one, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h : Tendsto (fun n : ℕ => ‖(p : c.K)‖ ^ n * ‖x‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).mul_const ‖x‖
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with n hn
  rwa [nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow]

theorem clear : Nonempty c.Clear := by
  let M := LinearMap.toMatrix' c.dual.symm.toLinearMap
  have h : ∀ᶠ d : ℕ in atTop, ∀ i j, ‖(p ^ d) • M i j‖ ≤ 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => c.decay _
  obtain ⟨d, hd⟩ := h.exists
  let β : c.Mat := of fun i j => ⟨_, hd i j⟩
  have hM : M * c.castMat c.α = 1 := by
    rw [castMat_α]
    unfold M
    rw [← LinearMap.toMatrix'_comp]
    simp
  refine ⟨d, β, c.castMat_inj ?_⟩
  have : c.castMat β = (p ^ d) • M := rfl
  rw [map_mul, map_pow, map_natCast, this, nsmul_eq_mul, Nat.cast_pow, mul_assoc, hM, mul_one]

def house : Blocks p where
  r := Fintype.card c.R.ι
  s := C.s
  nr := ⟨Fintype.card_pos.ne'⟩
  ρ := C.blocks.toMonoidHom.comp c.door
  continuous x y := (C.continuous_σ x.2 y.2).comp (c.continuous_gate x.1 y.1)

def inside : (c.R.ι → c.K) ≃ₗ[ℚ_[p]] (c.house C).rep :=
  (c.view.restrictScalars ℚ_[p]).trans C.mesh

theorem inside_act (g : AbsGal ℚ) (v : c.R.ι → c.K) :
    c.inside C (c.R.act g v) = (c.house C).rep.ρ g (c.inside C v) := by
  change C.mesh (c.view _) = _
  rw [view_act]
  exact C.mesh_mulVec _ _

end Core

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
