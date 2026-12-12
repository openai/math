module

import OAI.NumberTheory.Transcendence.Arith.Thesis.Spec
public import OAI.NumberTheory.Transcendence.Shared.Wave

public import OAI.NumberTheory.Transcendence.Arith.Thesis.Mellin
public import OAI.NumberTheory.Transcendence.Arith.Thesis.Fourier

/-! # Standard test tensors and gamma factors

See also `Shared.Wave` for the wave computations.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Place.Infinity

variable {w : InfinitePlace K}

/-- Pullback of a real Hermite wave to the local field. -/
def wave (hw : w.IsReal) (k : ℕ) (y : ℝ) (x : (inf w).Completion) : ℂ :=
  Wave.G k y (equivReal hw x)

lemma test_wave (hw : w.IsReal) (k : ℕ) (y : ℝ) :
    (inf w).Test (wave hw k y) := by
  obtain ⟨g,hg⟩ := Wave.G_schwartz k y
  exact (test_iff_real hw _).mpr ⟨g,funext fun _ => (hg _).symm⟩

lemma fourier_wave (hw : w.IsReal) (k : ℕ) (y : ℝ) (x) :
    (inf w).fourier (wave hw k y) x =
      ((y : ℂ) - Complex.I * equivReal hw x)^k *
        ((Wave.gaussian (equivReal hw x) : ℂ) * (Wave.gaussian y : ℂ)) := by
  rw [show wave hw k y = (fun z => (Wave.G k y (equivReal hw z) : ℂ)) by rfl,
    fourier_real hw (fun z => (Wave.G k y z : ℂ))]
  dsimp only
  rw [Real.fourier_real_eq_integral_exp_smul, ← Wave.G_fourier]
  congr 1
  funext t
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast; ring

lemma fourier_wave_small (hw : w.IsReal) {k : ℕ} (hk : k = 0 ∨ k = 1) :
    (inf w).fourier (wave hw k 0) = fun x => (-Complex.I)^k * wave hw k 0 x := by
  funext x
  rw [fourier_wave]
  rcases hk with rfl|rfl
  · simp [wave,Wave.G,Wave.H_zero]
  · simp [wave,Wave.G,Wave.H_one,mul_assoc]

end Place.Infinity

namespace CFT.Hecke
open Thesis Place Infinity

variable (ψ : Hecke K)

lemma localZeta_wave {w : InfinitePlace K} (hw : w.IsReal) (k : ℕ)
    (hk : ψ.parity w = (-1)^k) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (inf w) (wave hw k 0) s = Wave.J k s :=
  (ψ.localZeta_real hw k hk (fun x => Wave.G k 0 x) s).trans (Wave.G_mellin k hs).2

/-- 0 or 1 at each infinite place. -/
def parityBit (w : InfinitePlace K) : ℕ :=
  if ψ.parity w = 1 then 0 else 1

lemma parityBit_small (w : InfinitePlace K) :
    ψ.parityBit w = 0 ∨ ψ.parityBit w = 1 := by
  unfold parityBit; split <;> simp

lemma parity_eq_bit (w : InfinitePlace K) : ψ.parity w = (-1)^(ψ.parityBit w) := by
  unfold parityBit; split
  · simpa
  · next h => simpa using (ψ.parity_eq_or w).resolve_left h

lemma parityBit_inv (w : InfinitePlace K) : ψ⁻¹.parityBit w = ψ.parityBit w := by
  simp [parityBit, parity]
  rfl

lemma parityBit_one (w : InfinitePlace K) : (1 : Hecke K).parityBit w = 0 := by
  simp [parityBit, parity]

/-- Standard test giving L. -/
def standard : Tests K
  | .inf w =>
    if h : w.IsReal then wave h (ψ.parityBit w) 0
    else fun x => Real.exp (-(2*Real.pi) * ‖x‖^2)
  | .fin w =>
    if ψ.Unramified w then (fin w).basic
    else CFT.Char.unitTest (fin w) ((ψ.component (fin w))⁻¹)

lemma standard_real {w : InfinitePlace K} (hw : w.IsReal) :
    ψ.standard (inf w) = wave hw (ψ.parityBit w) 0 := by
  rw [standard,dite_eq_left hw]

lemma standard_complex {w : InfinitePlace K} (hw : w.IsComplex) :
    ψ.standard (inf w) =
      fun x => (Real.exp (-(2*Real.pi) * ‖equivComplex hw x‖^2) : ℂ) := by
  rw [standard,dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr hw)]
  simp

lemma test_standard : Thesis.Test ψ.standard where
  each v := by
    cases v with
    | inf w =>
      rcases w.isReal_or_isComplex with hw|hw
      · rw [standard_real _ hw]; exact test_wave ..
      · rw [standard_complex _ hw,test_iff_complex hw]
        exact ⟨Wave.schwartz ℂ (show 0 < 2*Real.pi by positivity),rfl⟩
    | fin w =>
      rw [standard]
      split
      · exact test_basic _
      · exact CFT.Char.test_unitTest ..
  basic := eventually_iff_fin.mpr (ψ.eventually_unramified.mono fun w h => by rw [standard,ite_eq_left h])

lemma localZeta_standard_fin (w : FinPlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (fin w) (ψ.standard (fin w)) s = (ψ.eulerDen w s)⁻¹ := by
  rw [standard]
  split
  · next h => exact ψ.localZeta_basic w h hs
  · next h => simp [localZeta_unitTest,eulerDen,euler,h]

/-- Gamma factor, with constant from our complex multiplicative measure. -/
def gammaFactor (w : InfinitePlace K) (s : ℂ) : ℂ :=
  if w.IsReal then Complex.Gammaℝ (s + ψ.parityBit w)
  else Real.pi * Complex.Gammaℂ s

lemma localZeta_standard_inf (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (inf w) (ψ.standard (inf w)) s = ψ.gammaFactor w s := by
  rw [gammaFactor]
  split
  · next hw =>
    rw [standard_real _ hw,localZeta_wave _ hw _ (ψ.parity_eq_bit w) hs]
    rcases ψ.parityBit_small w with h|h <;> simp [h,Wave.J_zero,Wave.J_one]
  · next hw =>
    have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [standard_complex _ hc]
    exact (ψ.localZeta_complex hc (fun z => Real.exp (-(2*Real.pi) * ‖z‖^2)) s).trans
      (Wave.complex_mellin hs)

lemma gammaFactor_ne (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.gammaFactor w s ≠ 0 := by
  unfold gammaFactor
  split
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re,Complex.natCast_re]; positivity)
  · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero)
      (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs)
        (Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using add_pos hs zero_lt_one)))

lemma differentiable_gammaFactor_inv (w : InfinitePlace K) :
    Differentiable ℂ (fun s => (ψ.gammaFactor w s)⁻¹) := by
  have h := Complex.differentiable_Gammaℝ_inv
  unfold gammaFactor
  split
  · exact h.comp (differentiable_id.add_const _)
  · simp_rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
    exact (differentiable_const _).mul (h.mul (h.comp (differentiable_id.add_const _)))

/-- Reciprocal archimedean factor. -/
def invArch (s : ℂ) : ℂ :=
  ∏ w, (ψ.gammaFactor w s)⁻¹

lemma analyticAt_invArch (s : ℂ) : AnalyticAt ℂ ψ.invArch s :=
  (Differentiable.fun_finsetProd (fun w _ => ψ.differentiable_gammaFactor_inv w)).analyticAt _

lemma invArch_ne {s : ℂ} (hs : 0 < s.re) : ψ.invArch s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun w _ => inv_ne_zero (ψ.gammaFactor_ne w hs)

lemma invArch_one_zero : (1 : Hecke K).invArch 0 = 0 := by
  have h : Complex.Gammaℝ 0 = 0 := Complex.Gammaℝ_eq_zero_iff.mpr ⟨0,by simp⟩
  let w := Classical.arbitrary (InfinitePlace K)
  unfold invArch
  apply Finset.prod_eq_zero (Finset.mem_univ w)
  unfold gammaFactor
  split
  · simp [parityBit_one,h]
  · simp [← Complex.Gammaℝ_mul_Gammaℝ_add_one,h]

lemma invArch_ne_int [IsTotallyReal K] (n : ℤ)
    (h : ∀ w, ψ.parity w = (-1)^(1-n)) : ψ.invArch n ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun w _ => inv_ne_zero ?_
  rw [gammaFactor, ite_eq_left (IsTotallyReal.isReal w)]
  intro he
  obtain ⟨m,hm⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
  have hm' : n + ψ.parityBit w = -(2*m : ℤ) := by exact_mod_cast hm
  specialize h w
  rw [ψ.parity_eq_bit w,
    show 1-n = 1 + (ψ.parityBit w : ℤ) + 2*m by omega,
    zpow_add₀ (by simp), zpow_mul, zpow_ofNat, neg_one_sq,
    one_zpow, mul_one, zpow_add₀ (by simp), zpow_one,zpow_natCast] at h
  exact (show (-1 : qbar) ≠ 1 by norm_num) ((mul_eq_right₀ (by simp)).mp h.symm)

lemma standard_product {s L Z : ℂ} (hs : 0 < s.re)
    (hL : HasProd (fun w => (ψ.eulerDen w s)⁻¹) L)
    (hZ : HasProd (fun v => ψ.localZeta v (ψ.standard v) s) Z) :
    ψ.invArch s * Z = L := by
  have hf : HasProd (fun w => ψ.localZeta (fin w) (ψ.standard (fin w)) s) L := by
    simpa only [localZeta_standard_fin _ _ hs]
  rw [hZ.unique (hasProd_places _ hf), ← mul_assoc, invArch]
  simp_rw [localZeta_standard_inf _ _ hs, ← Finset.prod_mul_distrib,
    inv_mul_cancel₀ (ψ.gammaFactor_ne _ hs)]
  simp

private lemma hat_ratio [IsTotallyReal K] (v : Place K) :
    ∃ F : ℂ → ℂ, (∀ s, AnalyticAt ℂ F s) ∧
      ∀ s : ℂ, 0 < s.re →
        ψ.localZeta v (hat ψ⁻¹.standard v) s =
          ψ.localZeta v (ψ.standard v) s * F s := by
  cases v with
  | fin w =>
    obtain ⟨F,ha,h⟩ := ψ.exists_localZeta_num (ψ⁻¹.test_standard.hat.each (fin w))
    refine ⟨F,ha,fun s hs => ?_⟩
    rw [localZeta_standard_fin _ _ hs,h s hs,mul_comm]
  | inf w =>
    refine ⟨fun _ => (-Complex.I)^(ψ.parityBit w), fun _ => analyticAt_const, fun s _ => ?_⟩
    have hw := IsTotallyReal.isReal w
    rw [hat, standard_real _ hw, standard_real _ hw, parityBit_inv,
      fourier_wave_small hw (ψ.parityBit_small w), localZeta_mul, mul_comm]

/-- The right half-plane product for the dual test is that for the standard test
times an entire function. -/
lemma dual_product [IsTotallyReal K] :
    ∃ F : ℂ → ℂ, (∀ s, AnalyticAt ℂ F s) ∧
      ∀ (s Z Z' : ℂ), 0 < s.re →
        HasProd (fun v => ψ.localZeta v (ψ.standard v) s) Z →
        HasProd (fun v => ψ.localZeta v (hat ψ⁻¹.standard v) s) Z' →
        Z' = Z * F s := by
  choose F ha h using ψ.hat_ratio
  have he : ∀ᶠ v in cofinite, hat ψ⁻¹.standard v = ψ.standard v := by
    filter_upwards [ψ⁻¹.test_standard.hat.basic, ψ.test_standard.basic] with v hv hv'
    exact hv.trans hv'.symm
  obtain ⟨S,hS⟩ := outside_finset he
  refine ⟨fun s => ∏ v ∈ S, F v s, ?_, fun s Z Z' hs hZ hZ' => ?_⟩
  · intro s
    exact Finset.analyticAt_fun_prod _ (fun v _ => ha v s)
  have hP : HasProd (fun v => if v ∈ S then F v s else 1) (∏ v ∈ S, F v s) := by
    have eq : (∏ v ∈ S, if v ∈ S then F v s else 1) = ∏ v ∈ S, F v s :=
      Finset.prod_congr rfl fun _ hv => ite_eq_left hv
    rw [← eq]
    exact hasProd_prod_of_ne_finset_one (fun _ hv => ite_eq_right hv)
  apply hZ'.unique
  convert! hZ.mul hP using 1
  funext v
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv, h v s hs]
  · rw [ite_eq_right hv, mul_one, hS v hv]

end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith
