module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanProd
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.HaarMean
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Finite-dimensional barycenter calculus on compact spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open MeasureTheory.Langlands

open Set Filter Topology _root_.MeasureTheory

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma dual_ext {V : Type} [AddCommGroup V] [Module ℝ V]
    {x y : V} (h : ∀ l : V →ₗ[ℝ] ℝ, l x = l y) : x = y := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro l
  rw [map_sub, h, sub_self]

namespace Mean

section

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
variable (m : Mean X)

/-- Finite-dimensional mean by duality (*arbitrary* linear extension on
discontinuous functions). -/
@[no_expose] def cen (f : X → V) : V :=
  let b := Module.finBasis ℝ V
  ∑ i, m.expect (fun x => b.coord i (f x)) • b i

lemma dual_cen (l : V →ₗ[ℝ] ℝ) (f : X → V) :
    l (m.cen f) = m.expect (fun x => l (f x)) := by
  unfold cen
  dsimp only
  simp only [map_sum,map_smul,smul_eq_mul, ← expect_mul_const, ← expect_sum]
  apply m.congr
  intro x
  simpa only [map_sum,map_smul,smul_eq_mul] using! congrArg l ((Module.finBasis ℝ V).sum_repr (f x))

lemma cen_congr {f g : X → V} (h : ∀ x, f x = g x) : m.cen f = m.cen g :=
  congrArg m.cen (funext h)

lemma cen_lin (l : V →ₗ[ℝ] W) (f : X → V) :
    m.cen (fun x => l (f x)) = l (m.cen f) :=
  dual_ext fun a => (m.dual_cen ..).trans (m.dual_cen (a.comp l) f).symm

lemma cen_const (v : V) : m.cen (fun _ => v) = v :=
  dual_ext fun _ => (m.dual_cen ..).trans (m.expect_const _)

lemma cen_add (f g : X → V) :
    m.cen (fun x => f x + g x) = m.cen f + m.cen g :=
  dual_ext fun l => by simp only [map_add, dual_cen, expect_add]

lemma cen_sub (f g : X → V) :
    m.cen (fun x => f x - g x) = m.cen f - m.cen g :=
  dual_ext fun l => by simp only [map_sub, dual_cen, expect_sub]

lemma cen_smul {𝕜 : Type} [Field 𝕜] [Algebra ℝ 𝕜] [Module 𝕜 V] [IsScalarTower ℝ 𝕜 V]
    (c : 𝕜) (f : X → V) :
    m.cen (fun x => c • f x) = c • m.cen f :=
  m.cen_lin ((LinearMap.lsmul 𝕜 V c).restrictScalars ℝ) f

lemma cen_smul_const (f : X → ℝ) (v : V) :
    m.cen (fun x => f x • v) = m.expect f • v :=
  dual_ext fun l => by simp only [dual_cen,map_smul,smul_eq_mul,expect_mul_const]

lemma continuous_cen [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] (f : X → V) : Continuous (fun m : Mean X => m.cen f) :=
  continuous_finsetSum _ fun _ _ => (continuous_expect _).smul continuous_const

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

lemma continuous_cen_right [CompactSpace X] {f : Y → X → V}
    (cf : Continuous (Function.uncurry f)) : Continuous (fun y => m.cen (f y)) := by
  let b := Module.finBasis ℝ V
  unfold cen
  dsimp only
  refine continuous_finsetSum _ fun i _ => Continuous.smul ?_ continuous_const
  exact m.continuous_mean ((b.coord i).continuous_of_finiteDimensional.comp cf)

lemma cen_congr_support [CompactSpace X] {f g : X → V} (cf : Continuous f)
    (cg : Continuous g) (h : ∀ x ∈ m.support, f x = g x) :
    m.cen f = m.cen g := by
  refine dual_ext fun l => ?_
  rw [dual_cen, dual_cen]
  exact m.congr_support (l.continuous_of_finiteDimensional.comp cf)
    (l.continuous_of_finiteDimensional.comp cg) (fun x hx => congrArg l (h x hx))

lemma cen_map (p : X → Y) (cp : Continuous p) {f : Y → V} (cf : Continuous f) :
    (m.map p cp).cen f = m.cen (fun x => f (p x)) :=
  dual_ext fun l => by
    rw [dual_cen,dual_cen]
    exact m.expect_map p cp (l.continuous_of_finiteDimensional.comp cf)

variable [CompactSpace Y]

lemma cen_prod (n : Mean Y) {f : X × Y → V} (cf : Continuous f) :
    (m.prod n).cen f = m.cen (fun x => n.cen fun y => f (x,y)) :=
  dual_ext fun l => by
    simp only [dual_cen]
    exact m.expect_prod n (l.continuous_of_finiteDimensional.comp cf)

lemma cen_swap [CompactSpace X] [T2Space X] [T2Space Y] (n : Mean Y)
    {f : X → Y → V} (cf : Continuous (Function.uncurry f)) :
    m.cen (fun x => n.cen fun y => f x y) = n.cen fun y => m.cen fun x => f x y :=
  dual_ext fun l => by
    simp only [dual_cen]
    exact m.swap n (l.continuous_of_finiteDimensional.comp cf)

end
section

variable {A : Type} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]

lemma cen_const_mul (m : Mean X) (v : A) (f : X → A) :
    m.cen (fun x => v * f x) = v * m.cen f :=
  m.cen_lin (LinearMap.mulLeft ℝ v) f

lemma cen_mul_const (m : Mean X) (f : X → A) (v : A) :
    m.cen (fun x => f x * v) = m.cen f * v :=
  m.cen_lin (LinearMap.mulRight ℝ v) f

end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

lemma norm_cen_le (m : Mean X) {f : X → V} (cf : Continuous f) :
    ‖m.cen f‖ ≤ m.expect (fun x => ‖f x‖) := by
  obtain ⟨l,hl,e⟩ := exists_dual_vector'' ℝ (m.cen f)
  change l.toLinearMap (m.cen f) = ‖m.cen f‖ at e
  rw [← e,m.dual_cen]
  exact m.mono (l.continuous.comp cf) cf.norm (fun x =>
    (le_abs_self _).trans ((l.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hl)))


end Mean

variable {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {f : G → V}

lemma haar_cen_left (a : G) (cf : Continuous f) :
    (Haar G).cen (fun x => f (a * x)) = (Haar G).cen f :=
  dual_ext fun l => by
    simp only [Mean.dual_cen]
    exact haar_left a (l.continuous_of_finiteDimensional.comp cf)

lemma haar_cen_right (a : G) (cf : Continuous f) :
    (Haar G).cen (fun x => f (x * a)) = (Haar G).cen f :=
  dual_ext fun l => by
    simp only [Mean.dual_cen]
    exact haar_right a (l.continuous_of_finiteDimensional.comp cf)

lemma haar_cen_inv (cf : Continuous f) :
    (Haar G).cen (fun x => f x⁻¹) = (Haar G).cen f :=
  dual_ext fun l => by
    simp only [Mean.dual_cen]
    exact haar_inv (l.continuous_of_finiteDimensional.comp cf)

lemma haar_cen_integral [MeasurableSpace G] [BorelSpace G] (cf : Continuous f) :
    (Haar G).cen f = ∫ x, f x ∂haarProb G :=
  dual_ext fun l => by
    have := FiniteDimensional.complete ℝ V
    rw [Mean.dual_cen, haar_integral (show Continuous (fun x => l (f x)) from
      l.continuous_of_finiteDimensional.comp cf)]
    exact l.toContinuousLinearMap.integral_comp_comm
      (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
