module

public import OAI.NumberTheory.Transcendence.Arith.Local.SenStatement
import OAI.NumberTheory.Transcendence.Arith.Local.SenRelative
import OAI.NumberTheory.Transcendence.Arith.Galois
import Mathlib.RingTheory.Trace.Basic

/-!
# Potential unramifiedness of Cp-trivial representations

Reduction to the relative approximation criterion. Use Qp-coordinates
on the matrix of `ρ(g⁻¹) - 1`. A coordinate functional on the coefficient
field takes the form `z ↦ tr(t*z)`. For each embedding σ, choose periods
very close to the scalar matrix with entry σ(t), by taking algebraic
linear combinations of the periods in the hypothesis (these remain
periods after shrinking the open subgroup). Sum over embeddings.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local.Sen

open Module Filter Topology IsUltrametricDist

variable {p : ℕ} [Fact p.Prime] {G : OpenSubgroup (GQp p)}
  {n E : Type} [Fintype n] [DecidableEq n] [Field E]
  [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]

local notation "F" => ℚ_[p]
local notation "K" => ℂ_[p]

private def Triv (ρ : G →* Matrix n n E) :=
  ∀ σ : E →ₐ[F] K, ∃ Y : Matrix n n K,
    IsUnit Y ∧ ∀ g : G, (ρ g).map σ * (g.val • Y) = Y

private def D (ρ : G →* Matrix n n E) (g : GQp p) : Matrix n n E := by
  classical
  exact if h : g ∈ G then ρ ((⟨g,h⟩ : G)⁻¹) - 1 else 0

omit [FiniteDimensional F E] in
private theorem period {ρ : G →* Matrix n n E} (ht : Triv ρ)
    (σ : E →ₐ[F] K) (M : Matrix n n K) (P : Matrix n n K → Prop) (hP : ∀ᶠ X in 𝓝 M, P X) :
    ∃ X, P X ∧ ∀ᶠ g : GQp p in 𝓝 1, g • X - X = (D ρ g).map σ * X := by
  obtain ⟨_, ⟨Y,rfl⟩, hY⟩ := ht σ
  let j := algebraMap (Qpbar p) K
  have hd : DenseRange (fun A : Matrix n n (Qpbar p) => A.map j) :=
    DenseRange.piMap (ι := n) fun _ => DenseRange.piMap (ι := n) fun _ =>
      (show DenseRange j from UniformSpace.Completion.denseRange_coe)
  have h : ∀ᶠ A : Matrix n n K in 𝓝 ((Y⁻¹).val * M), P (Y.val * A) :=
    ((continuous_const.mul continuous_id').tendsto _).eventually (by simpa using hP)
  obtain ⟨_, ha, A, rfl⟩ := mem_closure_iff_nhds.mp (hd _) _ h
  refine ⟨Y.val * A.map j, ha, ?_⟩
  have hfix : ∀ᶠ g : GQp p in 𝓝 1, ∀ i k, g (A i k) = A i k :=
    eventually_all.mpr fun i => eventually_all.mpr fun k =>
      eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (A i k)) _
  filter_upwards [hfix, G.isOpen.mem_nhds G.one_mem] with g hg hgG
  change g ∈ G at hgG
  let u : G := ⟨g, hgG⟩
  have hg' : g • A.map j = A.map j := by
    ext i k
    simp [j, ← algebraMap_gqp_apply, hg]
  have one : (1 : Matrix n n E).map σ = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have hY' : (ρ (u⁻¹)).map σ * Y.val = g • Y.val := by
    conv_lhs =>
      rw [← hY u, ← mul_assoc, ← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one, one,
        one_mul]
  have hmul (A B : Matrix n n K) : g • (A * B) = g • A * g • B :=
    Matrix.map_mul (L := A) (M := B) (f := MulSemiringAction.toRingHom _ K g)
  rw [hmul, hg', D, dite_eq_left hgG, Matrix.map_sub _ (map_sub _), one,
    sub_mul, one_mul, ← mul_assoc ((ρ (u⁻¹)).map σ), hY']

variable {J : Type} [Fintype J] (b : Basis J ℚ_[p] E)

private def coords (M : Matrix n n E) (a : n × n × J) : F :=
  b.repr (M a.1 a.2.1) a.2.2

omit [DecidableEq n] [FiniteDimensional F E] in
private theorem error_bound (σ : E →ₐ[F] K)
    (M : Matrix n n E) (B : Matrix n n K) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a i j, ‖σ (b a) * B i j‖ ≤ ε)
    (i j) :
    ‖(M.map σ * B) i j‖ ≤ ε * ‖coords b M‖ := by
  rw [Matrix.mul_apply]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rw [Matrix.map_apply, ← b.sum_repr (M i k), map_sum, Finset.sum_mul]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun a _ => ?_
  rw [map_smul, smul_mul_assoc, norm_smul, mul_comm ε]
  exact mul_le_mul (norm_le_pi_norm (coords b M) (i,k,a)) (h a k j)
    (norm_nonneg _) (norm_nonneg _)

private theorem approximate {ρ : G →* Matrix n n E} (ht : Triv ρ)
    (a : n × n × J) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : K, ∀ᶠ g : GQp p in 𝓝 1,
      ‖g • x - x - algebraMap F K (coords b (D ρ g) a)‖ ≤ ε * ‖coords b (D ρ g)‖ := by
  classical
  obtain ⟨i, j, k⟩ := a
  let T := E →ₐ[F] K
  let t := b.traceDual k
  let M (σ : T) : Matrix n n K := (σ t) • 1
  have he (A : Matrix n n E) :
      algebraMap F K (coords b A (i,j,k)) = ∑ σ : T, (A.map σ * M σ) i j := by
    rw [coords, ← b.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply,
      trace_eq_sum_embeddings]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    unfold M
    rw [map_mul, Matrix.mul_smul, mul_one, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, mul_comm]
  have per (σ : T) :
      ∃ X : Matrix n n K, (∀ l h r, ‖σ (b l) * (X - M σ) h r‖ ≤ ε) ∧
        ∀ᶠ g : GQp p in 𝓝 1, g • X - X = (D ρ g).map σ * X := by
    apply period ht σ (M σ)
    refine eventually_all.mpr fun l => eventually_all.mpr fun h => eventually_all.mpr fun r => ?_
    have c : Continuous (fun X => ‖σ (b l) * (X - M σ) h r‖) := by fun_prop
    exact (c.tendsto _).eventually (ge_mem_nhds (by simpa using hε))
  choose X hap hX using per
  refine ⟨∑ σ, X σ i j, ?_⟩
  filter_upwards [eventually_all.mpr hX] with g hg
  rw [he, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun σ _ => ?_
  change ‖(g • X σ - X σ) i j - _‖ ≤ _
  rw [hg, ← Matrix.sub_apply, ← mul_sub]
  exact error_bound b σ _ _ hε.le (hap σ) i j

private theorem potential {ρ : G →* Matrix n n E} (ht : Triv ρ) :
    ∃ (H : OpenSubgroup (GQp p)) (_ : H ≤ G),
      ∀ g : G, g.val ∈ H → g.val ∈ inertia p → ρ g = 1 := by
  let b := Module.finBasis F E
  obtain ⟨H, h⟩ := relative (fun g => coords b (D ρ g)) (approximate b ht)
  refine ⟨H ⊓ G, inf_le_right, fun g hg hi => ?_⟩
  have hD : D ρ g.val = 0 := by
    ext i j
    apply b.repr.injective
    rw [Matrix.zero_apply, map_zero]
    ext k
    exact congrFun (h g.val hg.1 hi) (i,j,k)
  rw [D, dite_eq_left g.prop, sub_eq_zero] at hD
  have hw : ρ g * ρ (g⁻¹) = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [show ρ (g⁻¹) = 1 from hD, mul_one] at hw
  exact hw

public theorem Theorem.assemblyStep : Theorem := by
  intro p hp G E _ _ _ n _ _ ρ _ ht
  exact potential ht

end OAI.NumberTheory.Transcendence.Arith.Local.Sen
