module

public import OAI.Yamabe.Uhlenbeck.HardyEstimate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.LinearCombination
public import OAI.Yamabe.Uhlenbeck.EnergyThreshold
public import OAI.Yamabe.Uhlenbeck.CovariantJets
import OAI.Yamabe.Uhlenbeck.GaugeCalculus
import OAI.Yamabe.Uhlenbeck.GaugeCommutators

namespace OAI

/-! # Dirac specialization via pairings and commutator -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace Yamabe.Uhlenbeck.Estimates.Hardy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {c : Fin 4 → V →L[ℝ] V}

/-- Dirac data needed from the bundle API. -/
public structure Fields (Ω : Set E4) (c : Fin 4 → V →L[ℝ] V)
    (u : E4 → V) (v : Fin 4 → E4 → V)
    (w : Fin 4 → Fin 4 → E4 → V)
    (h : E4 → ℝ) (k : Fin 4 → Fin 4 → E4 → ℝ) : Prop where
  reg : ContDiffOn ℝ 1 (fun x => ‖u x‖^2) Ω
  mag : ∀ i, ∀ x ∈ Ω, d i (fun x => ‖u x‖^2) x = 2 * ⟪u x, v i x⟫
  reg_pair : ∀ i j, ContDiffOn ℝ 1 (fun x => ⟪c i (u x), c j (v j x)⟫) Ω
  pair : ∀ i j, ∀ x ∈ Ω, d i (fun x => ⟪c i (u x), c j (v j x)⟫) x =
    ⟪c i (v i x), c j (v j x)⟫ + ⟪c i (u x), c j (w i j x)⟫
  comm : ∀ i j, ∀ x ∈ Ω, ‖w i j x - w j i x‖ ≤ k i j x * ‖u x‖
  op : ∀ x ∈ Ω, ‖∑ i, c i (v i x)‖ ≤ h x + hardySmall * ∑ i, ‖v i x‖
  small : ∀ i j, LpBound (volume.restrict Ω) 2 (k i j) hardySmall

/-- Double sum of second-derivative terms. Off-diagonal pairs
combine to a commutator; diagonal terms cancel. -/
private lemma curvature (hc : Clifford c) (u : V)
    (w : Fin 4 → Fin 4 → V) (k : Fin 4 → Fin 4 → ℝ)
    (comm : ∀ i j, ‖w i j - w j i‖ ≤ k i j * ‖u‖) :
    (∑ i, ∑ j, ⟪c i u, c j (w i j)⟫) ≤
    (∑ i, ⟪c i u, c i (w i i)⟫) + (∑ i, ∑ j, k i j) * ‖u‖^2 := by
  let b i j := ⟪c i u, c j (w i j)⟫
  have nn i j : 0 ≤ k i j * ‖u‖^2 := by
    rw [sq, ← mul_assoc]
    exact mul_nonneg ((norm_nonneg _).trans (comm i j)) (norm_nonneg _)
  have hb (i j) : b i j + b j i ≤
      (if i = j then 2*b i i else 0) + 2 * (k i j * ‖u‖^2) := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      linarith only [nn i i]
    rw [ite_eq_right hij, zero_add]
    unfold b
    rw [← real_inner_comm (c j u), cliff_cross hc hij _ u,
      ← sub_eq_add_neg, ← inner_sub_right, ← map_sub]
    calc
      _ ≤ ‖c i u‖ * ‖c j (w i j - w j i)‖ := real_inner_le_norm ..
      _ ≤ ‖u‖ * (k i j * ‖u‖) := by
        rw [cliff_norm hc, cliff_norm hc]
        exact mul_le_mul_of_nonneg_left (comm i j) (norm_nonneg _)
      _ ≤ _ := by linear_combination nn i j
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb i j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  conv_lhs at h => rhs; rw [Finset.sum_comm]
  unfold b at h
  linear_combination h/2

private lemma op_sq {h y : ℝ} (v : Fin 4 → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hy : 0 ≤ y)
    (hop : y ≤ h + hardySmall * ∑ i, v i) :
    y^2 ≤ 2*h^2 + 10^(-6:ℤ) * ∑ i, v i ^ 2 := by
  have hy' : y ≤ h + 0.0001 * ∑ i, v i :=
    hop.trans (by gcongr; exact Finset.sum_nonneg fun i _ => hv i; exact hardySmall_le)
  have sqs : (∑ i, v i)^2 ≤ 4 * ∑ i, v i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) v
  linear_combination
    pow_le_pow_left₀ hy hy' 2 + sq_nonneg (h-0.0001 * ∑ i, v i) +
      0.00000025 * sqs + 0.00000023 * sq_nonneg (∑ i, v i)

private def pairFun (c : Fin 4 → V →L[ℝ] V)
    (u : E4 → V) (v : Fin 4 → E4 → V) (i j : Fin 4) (x : E4) :=
  ⟪c i (u x), c j (v j x)⟫

private def current (c : Fin 4 → V →L[ℝ] V)
    (u : E4 → V) (v : Fin 4 → E4 → V) (i : Fin 4) (x : E4) :=
  pairFun c u v i i x - ∑ j, pairFun c u v i j x

private lemma d_sub {a b : E4 → ℝ} {x : E4}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (i : Fin 4) :
    d i (fun x => a x - b x) x = d i a x - d i b x := by
  simp [d, fderiv_fun_sub ha hb]

namespace Fields

variable {Ω : Set E4} {u : E4 → V} {v : Fin 4 → E4 → V} {w : Fin 4 → Fin 4 → E4 → V}
  {h : E4 → ℝ} {k : Fin 4 → Fin 4 → E4 → ℝ} (F : Fields Ω c u v w h k)
include F

private lemma div_ineq (hΩ : IsOpen Ω) (hc : Clifford c) {x : E4} (hx : x ∈ Ω) :
    (∑ i, ‖v i x‖^2) ≤
    diverg (current c u v) x + ‖∑ i, c i (v i x)‖^2 +
      (∑ i, ∑ j, k i j x) * ‖u x‖^2 := by
  have hd i j : DifferentiableAt ℝ (pairFun c u v i j) x :=
    dat hΩ hx (F.reg_pair i j)
  have slot i :
      d i (current c u v i) x =
      (‖v i x‖^2 + ⟪c i (u x), c i (w i i x)⟫) -
      ∑ j, (⟪c i (v i x), c j (v j x)⟫ + ⟪c i (u x), c j (w i j x)⟫) := by
    unfold current
    rw [d_sub (hd i i) (DifferentiableAt.fun_sum fun j _ => hd i j), d_sum (hd i)]
    unfold pairFun
    simp only [F.pair _ _ x hx, real_inner_self_eq_norm_sq, cliff_norm hc]
  rw [← real_inner_self_eq_norm_sq (∑ i, c i (v i x)), sum_inner]
  simp only [diverg, slot, Finset.sum_sub_distrib, Finset.sum_add_distrib, inner_sum]
  linear_combination curvature hc (u x) (fun i j => w i j x)
    (fun i j => k i j x) (fun i j => F.comm i j x hx)

private lemma currents (hΩ : IsOpen Ω) (hc : Clifford c)
    {r : ℝ} (hr : region true r ⊆ Ω) :
    Currents r (current c u v) (fun x => ‖u x‖^2)
      (fun x => ∑ i, ‖v i x‖^2)
      (fun x => 2 * h x ^ 2)
      (fun x => ∑ i, ∑ j, k i j x) := by
  refine ⟨F.reg.mono hr, ?_, ?_⟩
  · intro i
    exact ((F.reg_pair i i).sub (ContDiffOn.sum fun j _ => F.reg_pair i j)).mono hr
  · intro x hx
    replace hx := hr hx
    refine ⟨‖∑ i, c i (v i x)‖^2, _, ?_, fun i => F.mag i x hx, ?_,
      F.div_ineq hΩ hc hx⟩
    · simpa only [current, pairFun, cliff_inner hc, inner_sum]
        using mkJet hc (u x) (fun i => v i x)
    · exact op_sq _ (fun i => norm_nonneg _) (norm_nonneg _) (F.op x hx)

private lemma small_total {s : Set E4} (hs : s ⊆ Ω) :
    LpBound (volume.restrict s) 2 (fun x => ∑ i, ∑ j, k i j x) (threshold sobConst) := by
  refine ((LpBound.sum_all fun i => LpBound.sum_all (F.small i)).subset hs).trans ?_
  refine le_trans ?_ small_threshold
  simp
  linarith

end Fields

omit [InnerProductSpace ℝ V] in
private lemma ulp_mag_sq {I : Type*} {l : Filter I} {μ : Measure E4}
    {p q : ℝ≥0∞} [p.HolderTriple p q]
    {u : I → E4 → V} (hu : UniformLpBound l μ p u) :
    UniformLpBound l μ q (fun i x => ‖u i x‖^2) := by
  simpa only [sq] using hu.mul_norm hu

private lemma ulp_force {I : Type*} {l : Filter I} {μ : Measure E4}
    {p q : ℝ≥0∞} [p.HolderTriple p q]
    {h : I → E4 → ℝ} (hh : UniformLpBound l μ p h) :
    UniformLpBound l μ q (fun i x => 2 * h i x ^ 2) := by
  simpa only [sq] using (hh.mul hh).const_mul 2

variable {I : Type*} {l : Filter I} {punc : Bool} {r : ℝ}
  {u : I → E4 → V} {v : I → Fin 4 → E4 → V}
  {w : I → Fin 4 → Fin 4 → E4 → V}
  {h : I → E4 → ℝ} {k : I → Fin 4 → Fin 4 → E4 → ℝ}
  (hc : Clifford c)
  (hf : ∀ᶠ i in l, Fields (region punc r) c (u i) (v i) (w i) (h i) (k i))
include hc hf

local notation "μ" s:max => volume.restrict (region punc s)

public lemma fields_two
    (hu : InteriorLpBound l punc r 2 u) (hh : InteriorLpBound l punc r 2 h) :
    InteriorLpBound l punc r 4 u ∧ (∀ j, InteriorLpBound l punc r 2 (fun i => v i j)) := by
  suffices est : ∀ s, 0 < s → s < r →
      UniformLpBound l (μ s) 4 u ∧ (∀ j, UniformLpBound l (μ s) 2 (fun i => v i j)) from
    ⟨fun s a b => (est s a b).1, fun j s a b => (est s a b).2 j⟩
  intro s hs hsr
  obtain ⟨t,hst,htr⟩ := exists_between hsr
  have ht := hs.trans hst
  have H := interior_one sob_actual hs hst
    (hf.mono fun i hi => ⟨_, hi.currents (isOpen_region ..) hc (punctured_sub _ htr.le)⟩)
    (ulp_mag_sq (hu t ht htr)) (ulp_force (hh t ht htr))
    (hf.mono fun i hi => hi.small_total (region_mono htr.le))
  refine ⟨ulp_of_sq H.2 (by norm_num), fun j => ulp_of_sq (H.1.mono' ?_) (one_mul _)⟩
  refine .of_forall fun i x => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖v i j x‖) (Finset.mem_univ j)

public lemma fields_four
    (hu : InteriorLpBound l punc r 4 u) (hh : InteriorLpBound l punc r 4 h) :
    InteriorLpBound l punc r 8 u := by
  intro s hs hsr
  obtain ⟨t,hst,htr⟩ := exists_between hsr
  have ht := hs.trans hst
  have hu2 := ulp_mag_sq (q := 2) (hu t ht htr)
  have H := interior sob_actual hs hst
    (hf.mono fun i hi => ⟨_, hi.currents (isOpen_region ..) hc (punctured_sub _ htr.le)⟩)
    (fun _ => .inr rfl)
    (hu2.mul hu2) (hu2.mul (ulp_force (q := 2) (hh t ht htr)))
    (hf.mono fun i hi => hi.small_total (region_mono htr.le))
  refine ulp_of_sq (p := 4) (ulp_of_sq (p := 2) ?_ (by norm_num)) (by norm_num)
  exact H.2.congr (.of_forall fun _ _ => by rw [Real.norm_of_nonneg (sq_nonneg _), ← sq])

end Yamabe.Uhlenbeck.Estimates.Hardy

end

/-! # The Hardy–Dirac estimate for sections of a bundle -/

public section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Uhlenbeck.Estimates

open Hardy

open Manifolds RadialGauge Filter MeasureTheory
open scoped Yamabe.NormedInstances

variable
  {I G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

open scoped ContDiff

private lemma dirac_fields
    {s : Set E4} {P : Bundle E4 G} {A : Connection E4 G}
    {ρ : G →G (V ≃L[ℝ] V)} {c : Fin 4 → V →L[ℝ] V}
    {u : E4 → V} {h : E4 → ℝ}
    (regularConnection : RegularConnection P A s)
    (orth : ∀ g : G, ∀ v : V, ‖ρ g v‖ = ‖v‖)
    (hu : SmoothSection P ρ u s)
    (equiv : ∀ j (g : G) v, c j (ρ g v) = ρ g (c j v))
    (small : ∀ i j, LpBound (volume.restrict s) 2 (curvatureComponents P A i j)
      (hardySmall / (1 + ‖ρ.dLie‖)))
    (op : ∀ x ∈ s,
      ‖∑ j, c j (dv P A ρ j u x)‖ ≤
        h x + hardySmall * ∑ j, ‖dv P A ρ j u x‖) :
    Fields s c u
      (fun i => dv P A ρ i u)
      (fun i j => dv P A ρ i (dv P A ρ j u))
      h (fun i j x => ‖ρ.dLie‖ * ‖curvatureComponents P A i j x‖) := by
  have hv j := hu.dv_sec regularConnection j
  have hcu i := hu.linear ρ (c i) (equiv i)
  have hcv j := (hv j).linear ρ (c j) (equiv j)
  have lt : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  refine ⟨(hu.contDiffOn_norm_sq orth).of_le lt, fun i _ hx =>
    covariantDeriv_fderiv_norm_sq regularConnection hu orth hx _,
    fun i j => ((hcu i).contDiffOn_inner (hcv j) orth).of_le lt,
    ?_, ?_, op, ?_⟩
  · intro i j x hx
    have H := covariantDeriv_fderiv_inner regularConnection (hcu i) (hcv j) orth hx (E4.basis i)
    rw [covariantDeriv_linear regularConnection hu ρ (c i) (equiv i) hx,
      covariantDeriv_linear regularConnection (hv j) ρ (c j) (equiv j) hx] at H
    exact H
  · intro i j x hx
    rw [dv_comm regularConnection hu hx]
    let z := curvatureComponents P A i j x
    let T : V →L[ℝ] V := ρ.dLie z
    exact (T.le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_right (ρ.dLie.le_opNorm z) (norm_nonneg _))
  · intro i j
    refine ((small i j).norm.const_mul_of_nonneg (norm_nonneg _)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hardySmall_nonneg]

/-- Interior gauge-covariant Hardy estimate for a first-order Dirac
system. Valid also on a punctured ball, without a priori control of the
derivatives near the puncture. -/
theorem hardy
    {l : Filter I} {punc : Bool} {r : ℝ}
    {P : I → Bundle E4 G} {A : I → Connection E4 G}
    {ρ : G →G (V ≃L[ℝ] V)}
    {c : Fin 4 → V →L[ℝ] V}
    {u : I → E4 → V} {h : I → E4 → ℝ}
    (regularConnection : ∀ᶠ i in l, RegularConnection (P i) (A i) (region punc r))
    (orth : ∀ g : G, ∀ v : V, ‖ρ g v‖ = ‖v‖)
    (smooth : ∀ᶠ i in l, SmoothSection (P i) ρ (u i) (region punc r))
    (cliff : Clifford c)
    (equiv : ∀ j (g : G) v, c j (ρ g v) = ρ g (c j v))
    (small : ∀ᶠ i in l, ∀ k j,
      LpBound (volume.restrict (region punc r)) 2 (curvatureComponents (P i) (A i) k j)
        (hardySmall / (1 + ‖ρ.dLie‖)))
    (op : ∀ᶠ i in l, ∀ x ∈ region punc r,
      ‖∑ j, c j (dv (P i) (A i) ρ j (u i) x)‖ ≤
        h i x + hardySmall * ∑ j, ‖dv (P i) (A i) ρ j (u i) x‖) :
    (InteriorLpBound l punc r 2 u → InteriorLpBound l punc r 2 h →
      InteriorLpBound l punc r 4 u ∧
      (∀ j, InteriorLpBound l punc r 2 (fun i => dv (P i) (A i) ρ j (u i)))) ∧
    (InteriorLpBound l punc r 4 u → InteriorLpBound l punc r 4 h → InteriorLpBound l punc r 8 u) := by
  have F : ∀ᶠ i in l, Fields (region punc r) c (u i)
      (fun j => dv (P i) (A i) ρ j (u i))
      (fun j k => dv (P i) (A i) ρ j (dv (P i) (A i) ρ k (u i)))
      (h i)
      (fun j k x => ‖ρ.dLie‖ * ‖curvatureComponents (P i) (A i) j k x‖) := by
    filter_upwards [regularConnection,smooth,small,op] with i n m sm o
    exact dirac_fields n orth m equiv sm o
  exact ⟨fields_two cliff F, fields_four cliff F⟩

end Yamabe.Uhlenbeck.Estimates

end
end OAI
