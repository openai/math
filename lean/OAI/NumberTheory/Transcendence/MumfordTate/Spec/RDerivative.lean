module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RGram
public import OAI.NumberTheory.Transcendence.Exponential.Flow.PlaneDetExp
public import Mathlib.Tactic.Module

/-!
# ODE along nilpotent orbits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Set Filter Topology Matrix


open scoped ComplexOrder Matrix.Norms.Operator
open Complex (I)

variable {n : Type} [DecidableEq n] [Fintype n]
  {B : Pairing n} {F : Filtration n} {N : Mat n}

namespace Pairing.Positive

variable (hf : B.Positive F)
include hf

lemma ext_blocks {X Y : Mat n}
    (h : ∀ i j, B.gr F i * X * B.gr F j = B.gr F i * Y * B.gr F j) : X = Y := by
  have e i : B.gr F i * X = B.gr F i * Y := hf.ext_gr_right (fun j _ => h i j)
  have := Finset.sum_congr (s₁:=B.steps) rfl (fun i _ => e i)
  simpa [←Finset.sum_mul, hf.sum_gr] using this

lemma gr_mul_P (i j) :
    B.gr F i * B.P F j = if j ≤ i then B.gr F i else 0 := by
  apply hf.ext_gr_right
  intro k _
  rw [mul_assoc, hf.P_mul_gr]
  split_ifs <;> simp [hf.gr_mul] <;> grind

lemma gr_mul_A (i) : B.gr F i * B.A F = (-2*I*i) • B.gr F i := by
  apply hf.ext_gr_right; intro k _
  rw [mul_assoc, hf.A_mul_gr, mul_smul_comm, smul_mul_assoc, hf.gr_mul]
  split <;> simp_all

lemma gr_mul_C (i) : B.gr F i * B.C F = ((-1 : ℂ)^i) • B.gr F i := by
  apply hf.ext_gr_right; intro k _
  rw [mul_assoc, hf.C_mul_gr, mul_smul_comm, smul_mul_assoc, hf.gr_mul]
  split <;> simp_all

def block (_hf : B.Positive F) (i j : ℤ) : Mat n →ₗ[ℂ] Mat n where
  toFun X := B.gr F i * X * B.gr F j
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by rw [mul_smul_comm, smul_mul_assoc];rfl

lemma ext_blocks' {X Y : Mat n} (h : ∀ i j, hf.block i j X = hf.block i j Y) :
    X = Y := hf.ext_blocks h

lemma block_P_mul (i j p) (X) :
    hf.block i j (B.P F p * X) = if p ≤ i then hf.block i j X else 0 := by
  simp only [block, LinearMap.coe_mk, AddHom.coe_mk]
  rw [←mul_assoc _ _ X, hf.gr_mul_P]
  split <;> simp

lemma block_mul_P (i j p) (X) :
    hf.block i j (X * B.P F p) = if p ≤ j then hf.block i j X else 0 := by
  simp only [block, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc, hf.P_mul_gr]
  split <;> simp

lemma block_A_mul (i j) (X) :
    hf.block i j (B.A F * X) = (-2*I*i) • hf.block i j X := by
  simp only [block, LinearMap.coe_mk, AddHom.coe_mk]
  rw [←mul_assoc _ _ X, hf.gr_mul_A, smul_mul_assoc, smul_mul_assoc]

lemma block_mul_A (i j) (X) :
    hf.block i j (X * B.A F) = (-2*I*j) • hf.block i j X := by
  simp only [block, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc, hf.A_mul_gr, mul_smul_comm]

lemma block_C_mul (i j) (X) :
    hf.block i j (B.C F * X) = ((-1:ℂ)^i) • hf.block i j X := by
  simp only [block, LinearMap.coe_mk, AddHom.coe_mk]
  rw [←mul_assoc _ _ X, hf.gr_mul_C, smul_mul_assoc, smul_mul_assoc]

lemma block_mul_C (i j) (X) :
    hf.block i j (X * B.C F) = ((-1:ℂ)^j) • hf.block i j X := by
  simp only [block, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc, hf.C_mul_gr, mul_smul_comm]

lemma block_down (hl : Lowers N F) (i j) (h : i < j-1) : hf.block i j N = 0 := by
  have he : B.P F (j-1) * (N * B.gr F j) = N * B.gr F j := by
    apply Matrix.mulVec_injective
    funext x; rw [←mulVec_mulVec, ←mulVec_mulVec]
    exact (hf.proj _).fix _ (hl _ _ ((hf.proj_gr _).mem _).1)
  change B.gr F i * N * B.gr F j = 0
  rw [mul_assoc, ←he, ←mul_assoc, hf.gr_mul_P, ite_eq_right h.not_ge, zero_mul]

lemma block_tri (hl : Lowers N F) (hs : B.Skew N) (i j) :
    hf.block i j N = 0 ∨ i=j ∨ i=j-1 ∨ i=j+1 := by
  by_cases h:i<j-1
  · exact .inl (hf.block_down hl i j h)
  by_cases g:j < i-1
  · left
    have h' : Nᴴ * B.Q = -(B.Q*N) := eq_neg_of_add_eq_zero_left hs
    have he : B.gr F j * N * B.gr F i = 0 := hf.block_down hl j i g
    have e := congrArg (fun X => Xᴴ * B.Q) he
    rw [conjTranspose_mul, conjTranspose_mul, mul_assoc, mul_assoc, hf.gr_self,
      ←mul_assoc Nᴴ, h', neg_mul, mul_neg, mul_assoc B.Q,
      ←mul_assoc, hf.gr_self, mul_assoc, ← mul_assoc _ N,
      conjTranspose_zero, zero_mul, neg_eq_zero] at e
    exact B.isUnit.mul_left_cancel (by rw [mul_zero]; exact e)
  omega

lemma block_ad (i j) (X) :
    hf.block i j ⁅B.A F, X⁆ = (2*I*(j-i)) • hf.block i j X := by
  rw [Ring.lie_def, map_sub, hf.block_A_mul, hf.block_mul_A, ← sub_smul]
  congr 1; ring

lemma lie_C_anticomm (hl : Lowers N F) (hs : B.Skew N) :
    ⁅B.A F, N⁆ * B.C F = -(B.C F * ⁅B.A F, N⁆) := by
  apply hf.ext_blocks'
  intro i j
  rw [map_neg, hf.block_C_mul, hf.block_mul_C, hf.block_ad]
  rcases hf.block_tri hl hs i j with h | rfl | rfl | rfl
  · simp [h]
  · simp
  · simp [sub_eq_add_neg, zpow_add₀]
  · simp [zpow_add₀]

lemma ad_adj (hl : Lowers N F) (hs : B.Skew N) :
    ⁅B.A F, ⁅B.A F, N⁆⁆ =
      (-2:ℂ) • (N + (B.H F)⁻¹ * Nᴴ * B.H F) := by
  have he : (B.H F)⁻¹ * Nᴴ * B.H F = -(B.C F * N * B.C F) := by
    have h' : Nᴴ * B.Q = -(B.Q*N) := eq_neg_of_add_eq_zero_left hs
    apply hf.posDef.isUnit.mul_left_cancel
    rw [←mul_assoc, ←mul_assoc, mat_mul_inv hf.posDef.isUnit, one_mul, H, ←mul_assoc, h',
      mul_neg, ←mul_assoc, ←mul_assoc, mul_assoc _ (B.C F) (B.C F), hf.C_sq, mul_one, neg_mul]
  rw [he]
  apply hf.ext_blocks'
  intro i j
  rw [map_smul, map_add, map_neg, hf.block_mul_C, hf.block_C_mul, hf.block_ad, hf.block_ad,
    smul_smul, smul_smul]
  have hack : 2 * I * (2 * I) = -4 := by rw [← sq, mul_pow, Complex.I_sq]; norm_num
  have es : (-1:ℂ)^j * (-1:ℂ)^j = 1 := by rw [← mul_zpow];simp
  rcases hf.block_tri hl hs i j with h | h | rfl | rfl
  · simp [h]
  · simp [h, es]
  · simp [sub_eq_add_neg, zpow_add₀, es, hack];module
  · simp [zpow_add₀, es, hack];module

lemma P_update {g : Mat n} (hg : B.Positive (Spec.push g F))
    (hgu : IsUnit g) (he : gᴴ * B.Q = B.Q * g) (p : ℤ) :
    B.P (Spec.push g F) p * (g * B.P F p + g⁻¹ * (1 - B.P F p)) = g * B.P F p := by
  apply Matrix.mulVec_injective
  funext x
  rw [←mulVec_mulVec]
  symm
  refine hg.eq_P_iff.mpr ⟨?_, ?_⟩
  · rw [←mulVec_mulVec]
    exact mulVec_mem_push _ ((hf.proj p).mem _)
  rintro _ ⟨y, hy, rfl⟩
  rw [add_mulVec, mulVec_add, dotProduct_add]
  suffices star (g *ᵥ y) ⬝ᵥ B.Q *ᵥ (g⁻¹ * (1 - B.P F p)) *ᵥ x = 0 from (by simpa using this)
  rw [adjoint_dot, mulVec_mulVec, he, mulVec_mulVec, mul_assoc B.Q,
    ←mul_assoc g, mat_mul_inv hgu, one_mul, ←mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub,
    dotProduct_sub, hf.dot_P hy, sub_self]

end Pairing.Positive

def flow (N : Mat n) (t : ℝ) : Mat n := NormedSpace.exp (t • (I • N))

@[simp] lemma flow_zero (N : Mat n) : flow N 0 = 1 := by simp [flow]

lemma d_flow (N : Mat n) : HasDerivAt (flow N) (I • N) 0 := by
  simpa using! hasDerivAt_exp_smul_const (I • N) (0:ℝ)

lemma flow_adj (hs : B.Skew N) (t : ℝ) : (flow N t)ᴴ * B.Q = B.Q * flow N t := by
  rw [flow, ←Matrix.exp_conjTranspose]
  apply Eq.symm; exact SemiconjBy.exp_right (by
    rw [SemiconjBy, conjTranspose_smul, conjTranspose_smul, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, eq_neg_of_add_eq_zero_left hs]
    simp)

lemma dinv_one {X : ℝ → Mat n} {X' : Mat n} {t : ℝ} (h : HasDerivAt X X' t)
    (he : X t = 1) :
    HasDerivAt (fun t => (X t)⁻¹) (-X') t := by
  have g := hasFDerivAt_ringInverse (𝕜:=ℝ) (1 : (Mat n)ˣ)
  simp only [inv_one, Units.val_one] at g
  rw [show (1 : Mat n) = X t from he.symm] at g
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  simpa [he] using! g.comp_hasDerivAt t h

namespace Pairing.Positive

variable (hf : B.Positive F) (hl : Lowers N F) (hs : B.Skew N)
  (hp : ∀ᶠ t in 𝓝 0, B.Positive (Spec.push (flow N t) F))

include hf hl hs

lemma P_velocity (p : ℤ) :
    let P := B.P F p
    (I • N)*P - P * ((I • N)*P + -(I • N)*(1-P)) =
      (1/2 : ℂ) • ⁅⁅B.A F, N⁆, P⁆ := by
  dsimp only
  apply hf.ext_blocks'
  intro i j
  rw [Ring.lie_def _ (B.P F p), mul_sub, mul_one]
  simp only [map_sub, map_add, map_neg, map_smul, hf.block_P_mul, hf.block_mul_P, hf.block_ad]
  rcases hf.block_tri hl hs i j with h | rfl | rfl | rfl
  · simp [h]
  · split <;> simp
  all_goals split_ifs <;> first | omega | simp <;> module

include hp

lemma d_P (p : ℤ) :
    HasDerivAt (fun t => B.P (Spec.push (flow N t) F) p)
      ((1/2:ℂ) • ⁅⁅B.A F, N⁆, B.P F p⁆) 0 := by
  let P := B.P F p
  let X t := flow N t * P + (flow N t)⁻¹ * (1-P)
  let X' := (I • N)*P + -(I • N)*(1-P)
  have hX : HasDerivAt X X' 0 :=
    ((d_flow N).mul_const P).add ((dinv_one (d_flow N) (flow_zero N)).mul_const _)
  have hx : X 0 = 1 := by simp [X]
  have hd := ((d_flow N).mul_const P).mul (dinv_one hX hx)
  simp only [hx, inv_one, mul_one, flow_zero, one_mul, mul_neg, ←sub_eq_add_neg] at hd
  rw [←hf.P_velocity hl hs p]
  apply hd.congr_of_eventuallyEq
  have hu : ∀ᶠ t in 𝓝 0, IsUnit (X t) :=
    hX.continuousAt.eventually (Units.isOpen.mem_nhds (by simp [hx]))
  filter_upwards [hu, hp] with t hut hpt
  change _ = flow N t * B.P F p * (X t)⁻¹
  rw [←hf.P_update hpt (NormedSpace.isUnit_exp _) (flow_adj hs t),
    mul_assoc, mat_mul_inv hut, mul_one]

lemma d_grSum (c : ℤ → ℂ) :
    HasDerivAt (fun t => ∑ p ∈ B.steps, c p • B.gr (Spec.push (flow N t) F) p)
      ((1/2:ℂ) • ⁅⁅B.A F, N⁆, ∑ p ∈ B.steps, c p • B.gr F p⁆) 0 := by
  rw [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply HasDerivAt.fun_sum
  intro p _
  convert! ((hf.d_P hl hs hp p).sub (hf.d_P hl hs hp (p+1))).const_smul (c p) using 1
  simp only [gr, Ring.lie_def, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
  module

lemma d_A :
    HasDerivAt (fun t => B.A (Spec.push (flow N t) F))
      (N + (B.H F)⁻¹ * Nᴴ * B.H F) 0 := by
  have hd : HasDerivAt (fun t => B.A (Spec.push (flow N t) F))
      ((1/2:ℂ) • ⁅⁅B.A F, N⁆, B.A F⁆) 0 := hf.d_grSum hl hs hp _
  have hh : ⁅⁅B.A F, N⁆, B.A F⁆ = -⁅B.A F, ⁅B.A F, N⁆⁆ := by simp [Ring.lie_def]
  rwa [hh, hf.ad_adj hl hs,
    ← neg_smul, smul_smul, show (1/2:ℂ) * - -2=1 by norm_num, one_smul] at hd

lemma d_H : HasDerivAt (fun t => B.H (Spec.push (flow N t) F))
    (B.H F * ⁅N, B.A F⁆) 0 := by
  have hd : HasDerivAt (fun t => B.C (Spec.push (flow N t) F))
      ((1/2:ℂ) • ⁅⁅B.A F, N⁆, B.C F⁆) 0 := hf.d_grSum hl hs hp _
  have hh : (1/2:ℂ) • ⁅⁅B.A F, N⁆, B.C F⁆ = B.C F * ⁅N, B.A F⁆ := by
    rw [Ring.lie_def, hf.lie_C_anticomm hl hs]
    rw [Ring.lie_def, Ring.lie_def, mul_sub, mul_sub]
    module
  rw [hh] at hd
  rw [H, mul_assoc]
  exact hd.const_mul _

end Pairing.Positive

lemma Pairing.Positive.trace_sum (hf : B.Positive F) (hn : IsNilpotent N) :
    ∑ p ∈ Fr.steps B, (B.P F p * ((2*I) • N)).trace = -(B.A F * N).trace := by
  have hlo : B.P F B.model.lo = 1 := by
    apply Matrix.mulVec_injective; funext x; rw [one_mulVec]
    exact (hf.proj _).fix _ (by rw [hf.top]; exact Submodule.mem_top)
  have hhi : B.P F (B.model.hi+1) = 0 := by
    apply Matrix.mulVec_injective; funext x; rw [zero_mulVec]
    have := (hf.proj (B.model.hi+1)).mem x
    rwa [hf.bot, Submodule.mem_bot] at this
  have e : Fr.steps B = insert (B.model.hi+1) B.steps := by
    change Finset.Icc B.model.lo (B.model.hi+1) =
      insert _ (Finset.Icc B.model.lo B.model.hi)
    ext; simp; have := B.model.le; omega
  rw [e, Finset.sum_insert (by simp [Pairing.steps, H.VHS.Model.steps]), hhi, zero_mul,
    trace_zero, zero_add, ← add_eq_zero_iff_eq_neg, Pairing.A,
    Finset.sum_mul, Matrix.trace_sum, ← Finset.sum_add_distrib]
  let v (p : ℤ) := -2*I*(p-1 : ℂ)*(B.P F p * N).trace
  have hv : ∑ p ∈ B.steps, (v p - v (p+1)) = 0 := by
    rw [show B.steps = Finset.Icc B.model.lo B.model.hi from rfl, H.VHS.tele_Icc B.model.le]
    simp [v, hlo, hhi, (isNilpotent_trace_of_isNilpotent hn).eq_zero]
  rw [←hv]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [mul_smul_comm, smul_mul_assoc, trace_smul, trace_smul, Pairing.gr, sub_mul, trace_sub]
  unfold v
  rw [smul_eq_mul, smul_eq_mul]
  push_cast
  ring

lemma Fr.Valid.d_den {f : Fr n} (hf : f.Valid) (hp : B.Positive f.fil)
    (hs : B.Skew N) (hn : IsNilpotent N) :
    HasDerivAt (fun t => (f.act (flow N t)).den B)
      (f.den B * -(B.A f.fil * N).trace) 0 := by
  let U (t : ℝ) := flow N t * flow N t - 1
  have u : U 0 = 0 := by simp [U]
  have du : HasDerivAt U ((2*I) • N) 0 := by
    simpa only [flow_zero, mul_one, one_mul, two_mul, add_smul] using!
      ((d_flow N).mul (d_flow N)).sub_const 1
  let V p (t : ℝ) := 1 + B.P f.fil p * U t
  have v p : V p 0 = 1 := by simp [V, u]
  let w p := (B.P f.fil p * ((2*I) • N)).trace
  have dv p : HasDerivAt (fun t => (V p t).det) (w p) 0 := by
    have e : HasDerivAt (V p) _ 0 := (du.const_mul (B.P f.fil p)).const_add 1
    have d := ((Exponential.Flow.Plane.differentiable_det (V p 0)).hasFDerivAt.restrictScalars ℝ)
      |>.comp_hasDerivAt 0 e
    rw [show w p = _ from (Exponential.Flow.Plane.fderiv_det_one_apply _).symm]
    simpa only [ContinuousLinearMap.coe_restrictScalars', v] using! d
  have prod (s : Finset ℤ) :
      HasDerivAt (fun t => ∏ p ∈ s, (V p t).det) (∑ p ∈ s, w p) 0 := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact hasDerivAt_const ..
    | @insert p s hp ih =>
      simpa [hp, v] using! (dv p).mul ih
  have he t : (f.act (flow N t)).den B = f.den B * ∏ p ∈ steps B, (V p t).det :=
    hf.den_act hp (D := U t) (by rw [flow_adj hs, mul_assoc];simp [U, mul_sub])
  simp_rw [he]
  rw [←hp.trace_sum hn]
  exact (prod _).const_mul _

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
