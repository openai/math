module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngleProof.Scale
import OAI.NumberTheory.Langlands.PeterWeylDual
import OAI.NumberTheory.Langlands.URep.UDiffBasic
import OAI.NumberTheory.Langlands.MatLie.Banach
import OAI.NumberTheory.Langlands.LieInstance

/-!
# Clifford relation via the tensor trick
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.LocalLaw.AngleProof
open scoped RealInnerProductSpace
open LieAlg

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open scoped Matrix.Norms.L2Operator
open Finset
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem rho_der (X : URep G) (x : LieAlg G) :
    HasDerivAt (fun t : ℝ => X.ρ (exp (t • x))) (X.diff x) 0 := by
  simp only [X.ρ_exp, map_smul]
  exact MatLie.hasDerivAt_curve _

private theorem realizes (L : LieAlg G →ₗ[ℝ] ℝ) :
    ∃ f : C(G, ℂ), f ∈ trig G ∧ f 1 = 0 ∧
      ∀ x, HasDerivAt (fun t : ℝ => f (exp (t • x))) (L x : ℂ) 0 := by
  obtain ⟨X,hX⟩ := exists_urep_injective G
  have hi : Function.Injective X.diff := by
    intro x y h
    exact eq_of_exp_smul fun t => hX (by rw [X.ρ_exp, X.ρ_exp, map_smul, map_smul, h])
  obtain ⟨r,hr⟩ := X.diff.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let l := L.comp r
  let m : Module.Dual ℂ _ := Module.Dual.extendRCLike l
  let w : C(G, ℂ) := ⟨fun g => m (X.ρ g), m.continuous_of_finiteDimensional.comp X.continuous_ρ⟩
  have hw : w ∈ trig G := by
    have : w = ∑ i, ∑ j, m (Matrix.single i j 1) • X.coeff i j := by
      ext1 g
      simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, URep.coeff_apply,
        smul_eq_mul]
      rw [show w g = m (∑ i, ∑ j, Matrix.single i j (X.ρ g i j)) from
        congrArg m (X.ρ g).matrix_eq_sum_single]
      simp only [map_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (X.coeff_mem_trig i j)
  let u := (2 : ℂ)⁻¹ • (w + star w)
  have hu (g : G) : u g = (l (X.ρ g) : ℂ) := by
    change _ * (w g + (starRingEnd ℂ) (w g)) = _
    rw [Complex.add_conj, show (w g).re = _ from
      Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) l (X.ρ g)]
    push_cast
    ring
  refine ⟨u - u 1 • 1, Submodule.sub_mem _
    ((trig G).smul_mem _ ((trig G).add_mem hw (star_mem_trig hw)))
    ((trig G).smul_mem _ one_mem_trig), by simp, fun x => ?_⟩
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, hu]
  rw [← show l (X.diff x) = L x from congrArg L (LinearMap.congr_fun hr x)]
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    (l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (rho_der X x))).sub_const _

private def Mixed (x y : LieAlg G) (f : C(G, ℂ)) (z : ℂ) :=
  ∃ d : ℝ → ℂ, (∀ t : ℝ, HasDerivAt (fun s : ℝ => f (exp (t • x) * exp (s • y))) (d t) 0) ∧
    HasDerivAt d z 0

private theorem second {x y : LieAlg G} {f : C(G, ℂ)} (hf : f 1 = 0) {z z' a b : ℂ}
    (hx : HasDerivAt (fun t : ℝ => f (exp (t • x))) a 0)
    (hy : HasDerivAt (fun t : ℝ => f (exp (t • y))) b 0)
    (h : Mixed x y f z) (h' : Mixed x y (f * f) z') :
    z' = (2*a) * b := by
  obtain ⟨d,hd,D⟩ := h
  obtain ⟨e,he,E⟩ := h'
  have hb : d 0 = b := (hd 0).unique (by simpa)
  have : e = fun t => (2 * f (exp (t • x))) * d t := by
    funext t
    apply (he t).unique
    have hm := (hd t).mul (hd t)
    simp only [zero_smul,exp_zero,mul_one] at hm
    rw [mul_comm (d t), ← two_mul, ← mul_assoc] at hm
    exact hm
  rw [this] at E
  have hm := (hx.const_mul 2).mul D
  simp only [hb,zero_smul,exp_zero,hf,mul_zero,zero_mul,add_zero] at hm
  exact E.unique hm

variable {ι : Type} [Fintype ι]

private theorem vanishes (b : ι → LieAlg G) (Δ : ι → ι → ℝ)
    (h : ∀ X : UDual G, ∑ i, ∑ j, Δ i j • (X.diff (b i) * X.diff (b j)) = 0)
    (f : C(G, ℂ)) (hf : f ∈ trig G) :
    ∃ z : ι → ι → ℂ, (∀ i j, Mixed (b i) (b j) f (z i j)) ∧
      ∑ i, ∑ j, Δ i j • z i j = 0 := by
  rw [trig_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨X,m,n,rfl⟩ := hf
    refine ⟨fun i j => (X.diff (b i) * X.diff (b j)) m n, fun i j => ?_, ?_⟩
    · refine ⟨_, fun t => X.urep.hasDerivAt_coeff _ _ _ _, ?_⟩
      exact (Matrix.entryLinearMap ℝ ℂ m n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        0 ((rho_der X.urep (b i)).mul_const (X.diff (b j)))
    · simpa [Matrix.sum_apply] using congrArg (fun a => a m n) (h X)
  | zero =>
    exact ⟨fun _ _ => 0, fun _ _ => ⟨fun _ => 0, fun _ => hasDerivAt_const _ _, hasDerivAt_const _ _⟩,
      by simp⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a,ha,h1⟩ := ha
    obtain ⟨b,hb,h2⟩ := hb
    refine ⟨fun i j => a i j + b i j, fun i j => ?_,
      by simp only [smul_add,sum_add_distrib,h1,h2,add_zero]⟩
    obtain ⟨x,hx,hX⟩ := ha i j
    obtain ⟨y,hy,hY⟩ := hb i j
    exact ⟨_, fun t => (hx t).add (hy t), hX.add hY⟩
  | smul c _ _ ha =>
    obtain ⟨a,ha,h1⟩ := ha
    refine ⟨fun i j => c * a i j, fun i j => ?_, ?_⟩
    · obtain ⟨x,hx,hX⟩ := ha i j
      exact ⟨_, fun t => (hx t).const_mul c, hX.const_mul c⟩
    · simp only [← mul_smul_comm, ← mul_sum, h1, mul_zero]

private theorem quad (b : ι → LieAlg G) (Δ : ι → ι → ℝ)
    (h : ∀ X : UDual G, ∑ i, ∑ j, Δ i j • (X.diff (b i) * X.diff (b j)) = 0)
    (L : LieAlg G →ₗ[ℝ] ℝ) :
    ∑ i, ∑ j, Δ i j * L (b i) * L (b j) = 0 := by
  obtain ⟨f,hf,h0,hd⟩ := realizes L
  obtain ⟨_,hm,_⟩ := vanishes _ _ h f hf
  obtain ⟨z,hm2,h2⟩ := vanishes _ _ h (f*f) (mul_mem_trig hf hf)
  apply Complex.ofReal_injective
  push_cast
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [mul_zero, ← h2, mul_sum]
  refine sum_congr rfl fun i _ => (mul_sum ..).trans (sum_congr rfl fun j _ => ?_)
  rw [second h0 (hd _) (hd _) (hm i j) (hm2 i j), Complex.real_smul]
  ring

private theorem gram_quad {J : LieAlg G →ₗ[ℝ] (V →L[ℝ] V)} {d : UDual G → ℝ}
    (hd : ∀ X, SquareLaw J X (d X))
    (b : OrthonormalBasis ι ℝ (LieAlg G)) (v w : V) (hw : ‖w‖ = 1) (x : LieAlg G) :
    ⟪J x v,J x v⟫ = ⟪v,v⟫ * ⟪J x w,J x w⟫ := by
  let Δ i j := ⟪J (b i) v,J (b j) v⟫ - ‖v‖^2 * ⟪J (b i) w,J (b j) w⟫
  have h (X : UDual G) : ∑ i, ∑ j, Δ i j • (X.diff (b i) * X.diff (b j)) = 0 := by
    simp only [Δ, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum]
    rw [hd X b, hd X b, hw, one_pow, mul_one, smul_smul, mul_comm _ (‖v‖^2), sub_self]
  apply sub_eq_zero.mp
  rw [real_inner_self_eq_norm_sq v, ← b.sum_repr' x, map_sum, ← quad b Δ h (innerₛₗ ℝ x)]
  simp only [map_smul, _root_.sum_apply, smul_apply,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change _ = Δ i j * ⟪x,b i⟫ * ⟪x,b j⟫
  simp only [Δ, real_inner_comm]
  ring

theorem clifford [Nontrivial V] {J : LieAlg G →ₗ[ℝ] (V →L[ℝ] V)} {d : UDual G → ℝ}
    (h : Angular J) (hd : ∀ X, SquareLaw J X (d X)) : Clifford J := by
  obtain ⟨w,hw⟩ : ∃ w : V, ‖w‖ = 1 := by
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩
  intro x
  use -⟪J x w,J x w⟫
  have g v := gram_quad hd (stdOrthonormalBasis ℝ _) v w hw x
  ext v
  refine ext_inner_right ℝ fun u => ?_
  change ⟪J x (J x v),u⟫ = ⟪(-⟪J x w,J x w⟫) • v,u⟫
  rw [h.skew, real_inner_smul_left]
  have h' := g (v+u)
  simp only [map_add, inner_add_left, inner_add_right, real_inner_comm] at h' ⊢
  linear_combination (-h' + g v + g u)/2

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngleProof
