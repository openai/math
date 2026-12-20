module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Units
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory MeasureTheory.Measure Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {K M : Type} [NontriviallyNormedField K]
  [NormedRing M] [NormedAlgebra K M] [FiniteDimensional K M]

private theorem det_change (p A : Module.End K M)
    (hp : p 1 = 1) (hp' : ∀ x y, p (p x * y) = p x * p y)
    (ha : ∀ x, A (p x) = p x)
    (s : ℕ) (z : M) (hz : p z = 1) :
    LinearMap.det (A - 1 + s • (p * LinearMap.mulRight K z)) =
      LinearMap.det (A - 1 + s • p) := by
  let T := LinearMap.mulRight K z - 1
  let H := A - 1 + s • p
  let Q := p * T
  have pq : p * Q = Q := by
    ext x
    change p (p (T x)) = p (T x)
    simpa only [hp, mul_one] using hp' (T x) 1
  have aq : A * Q = Q := by ext x; exact ha _
  have qp : Q * p = 0 := by
    ext x
    change p (p x * z - p x) = 0
    have hh : p (p x) = p x := by simpa only [hp,mul_one] using hp' x 1
    rw [map_sub,hp',hz,mul_one,hh,sub_self]
  have symm : LinearMap.det (1 + p * Q) = LinearMap.det (1 + Q * p) := by
    let b := Module.finBasis K M
    rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b]
    simp only [map_add, LinearMap.toMatrix_one, LinearMap.toMatrix_mul]
    exact Matrix.det_one_add_mul_comm ..
  rw [pq,qp,add_zero,map_one] at symm
  have eq : H * (1 + Q) = A - 1 + s • (p * LinearMap.mulRight K z) := by
    unfold H
    rw [mul_add,mul_one,add_mul,sub_mul,aq,one_mul,sub_self,zero_add,
      smul_mul_assoc,pq,add_assoc, ← smul_add]
    unfold Q T
    rw [mul_sub,mul_one,add_sub_cancel]
  rw [← eq, map_mul,symm,mul_one]

omit [FiniteDimensional K M] in
private theorem power_deriv (p : M →L[K] M) (hp : p 1 = 1) (s : ℕ) :
    HasFDerivAt (fun x => p x ^ s) (s • p) 1 := by
  induction s with
  | zero => simpa only [pow_zero, zero_nsmul] using
      (hasFDerivAt_const (𝕜 := K) (1 : M) (1 : M))
  | succ s ih =>
    simp_rw [pow_succ', succ_nsmul]
    have h := p.hasFDerivAt.mul' ih
    simp only [hp, one_pow, MulOpposite.op_one, one_smul] at h
    exact h

variable [ProperSpace K]

private theorem chart_deriv (p a : Module.End K M) (hp : p 1 = 1) (ha : a 1 = 1) (s : ℕ) :
    HasFDerivAt (fun x => Ring.inverse x * p x ^ s * a x)
      ((LinearMap.toContinuousLinearMap (a - 1 + s • p))) 1 := by
  have := FiniteDimensional.complete K M
  have h := ((hasFDerivAt_ringInverse (𝕜 := K) (1 : Mˣ)).mul'
    (power_deriv (LinearMap.toContinuousLinearMap p) hp s)).mul' (LinearMap.toContinuousLinearMap a).hasFDerivAt
  convert! h using 1
  ext x
  simp [hp,ha]
  abel

/--
Orbit chart calculation. Write the chart as
`F(g) = g⁻¹ * q(g)^s * α(g) * δ`, where `α = Ad(δ) σ`
and `q(g) = p(g g₀⁻¹)`.
-/
theorem pulse_orbit [JacGround K] [VectorJac K]
    (u : G →* M) (hu : IsOpenEmbedding u)
    (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (p a : Module.End K M)
    (hp : p 1 = 1) (hp' : ∀ x y, p (p x * y) = p x * p y)
    (ha : ∀ x, a (p x) = p x)
    (α : G →* G) (hα : ∀ g, u (α g) = a (u g)) (δ g₀ g : G)
    (s : ℕ)
    (hn : LinearMap.det (a - 1 + s • p) ≠ 0)
    (F : G → G)
    (hq : p (u (g * g₀⁻¹)) = 1)
    (hf : ∀ᶠ x in 𝓝 g,
      u (F x) = u x⁻¹ * p (u (x * g₀⁻¹)) ^ s * u (α x) * u δ) :
    Pulse ν ν F g ‖LinearMap.det (a - 1 + s • p)‖ := by
  apply Pulse.untranslate g (α g * δ)⁻¹
  let q := p * LinearMap.mulRight K (u (g * g₀⁻¹))
  have q1 : q 1 = 1 := by change p (1 * _) = _; rw [one_mul,hq]
  have a1 : a 1 = 1 := hp ▸ ha 1
  let f (y) := g * F (y*g) * (α g * δ)⁻¹
  let P (x) := Ring.inverse x * q x ^ s * a x
  have P1 : P 1 = 1 := by simp [P,q1,a1]
  have hm : ∀ᶠ y in 𝓝 (1 : G), P (u y) = u (f y) := by
    have tend : Tendsto (· * g) (𝓝 1) (𝓝 g) := by
      simpa using (show Continuous (· * g) from continuous_id.mul continuous_const).tendsto 1
    filter_upwards [tend.eventually hf] with y hy
    change Ring.inverse (u y) * p (u y * u (g * g₀⁻¹)) ^ s * a (u y) = _
    have inv : Ring.inverse (u y) = u y⁻¹ := Ring.inverse_unit (u.toHomUnits y)
    unfold f
    conv_rhs => rw [map_mul,map_mul,hy]
    rw [inv, ← map_mul u, ← hα, ← mul_assoc y g g₀⁻¹, map_mul α]
    simp only [← mul_assoc]
    rw [← map_mul u g, mul_inv_rev y, mul_inv_cancel_left]
    simp only [mul_assoc, ← map_mul u]
    rw [← mul_assoc (α g), mul_inv_cancel, mul_one]
  have hd : LinearMap.det (a - 1 + s • q) = LinearMap.det (a - 1 + s • p) :=
    det_change p a hp hp' ha s _ hq
  rw [← hd] at hn ⊢
  refine pulse_units ν u hu f ?_ P hm _ ?_ (chart_deriv q a q1 a1 s) hn
  · exact hu.injective (by rw [← hm.self_of_nhds, map_one, P1])
  · have := FiniteDimensional.complete K M
    exact ((analyticAt_inverse (1 : Mˣ)).mul
      ((LinearMap.toContinuousLinearMap q).analyticAt 1 |>.pow s)).mul
      ((LinearMap.toContinuousLinearMap a).analyticAt 1)

end OAI.NumberTheory.RankCircuits.LT.Geo
