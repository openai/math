module

public import OAI.NumberTheory.Transcendence.Arith.Thesis.Poisson
public import OAI.NumberTheory.Transcendence.Arith.Thesis.Functional

/-! # Tate zeta for pure tensors
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {K : Type*} [Field K] [NumberField K]

open CFT Idele

/-- Theta omitting the zero term. -/
def thetaStar (f : Tests K) : Idele K → ℂ :=
  periodize (fun t => tensor f (toAdele t))

lemma periodic_thetaStar (f : Tests K) : Periodic (thetaStar f) := by
  intro t x
  unfold thetaStar periodize
  simp_rw [mul_assoc, ← map_mul]
  exact (Equiv.mulLeft x).tsum_eq (fun y => tensor f (toAdele (t * diag y)))

variable {f : Tests K}

lemma Test.thetaStar_add (hf : Test f) (t : Idele K) :
    thetaStar f t + tensor f 0 = theta f t := by
  have hs : Summable (fun x : K => tensor f (toAdele t * algebraMap K (Adele K) x)) :=
    (hf.dilate t).summable
  rw [theta, hs.tsum_eq_add_tsum_ite 0, ← Units.val_injective.tsum_eq,
    map_zero, mul_zero, add_comm]
  · simp [thetaStar, periodize]
  intro x hx
  have hx' : x ≠ 0 := by
    rintro rfl
    exact hx (ite_eq_left rfl)
  exact ⟨Units.mk0 x hx', rfl⟩

lemma Test.thetaStar_pair (hf : Test f) :
    Tate.Pair (thetaStar f) (thetaStar (Thesis.hat f)) (tensor f 0) (tensor (Thesis.hat f) 0) := by
  intro t
  rw [hf.thetaStar_add, hf.hat.thetaStar_add]
  exact poisson_theta hf t

variable (ψ : Hecke K)

lemma Test.unfolded (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    Integrable (Tate.twist (thetaStar f) ψ s) (classSlice K) ∧
    HasProd (fun v => ψ.localZeta v (f v) s) (Tate.zeta (thetaStar f) ψ s) := by
  let g (v : Place K) (x : v.Completionˣ) := f v x * ψ.localTwist v s x
  have he : Tate.twist (thetaStar f) ψ s = periodize (tensorMul g) := by
    have eq (t) : tensorMul g t = tensor f (toAdele t) * ψ.zetaTwist s t := by
      rw [ψ.prod_localTwist]
      exact finprod_mul_distrib (hf.finite (toAdele t)) (ψ.finite_localTwist ..)
    funext t
    unfold Tate.twist thetaStar periodize
    simp_rw [eq, map_mul (ψ.zetaTwist s), Hecke.zetaTwist_diag, mul_one, tsum_mul_right]
  have hc : ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subgroup, g v x = 1 := by
    filter_upwards [hf.eventually_one, ψ.eventually_localTwist] with v hv hu x hx
    unfold g
    rw [hu x hx, mul_one]
    exact hv x ((v.mem_subgroup_subring x).mp hx).1
  have hs' := zero_lt_one.trans hs
  have hm : Multipliable (fun v => ∫ x, ‖g v x‖ ∂v.dmul) := by
    apply multipliable_of_bound _ hs
    filter_upwards [Place.eventually_iff_fin.mp hf.basic] with w hw
    simp only [g, hw, ψ.integral_norm_basic w hs']
    have hq : 1 < (w.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
    exact ⟨(one_le_inv_iff₀.mpr ⟨sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs')),
      sub_le_self _ (by positivity)⟩), le_rfl⟩
  obtain ⟨hi, hp, -⟩ := (projective K).integral g
    (fun v => ψ.localZeta_integrable (hf.each v) hs') hc hm
  obtain ⟨hi', he', -⟩ := periodize_unfold (f := tensorMul g) hi
  rw [Tate.zeta, he, he']
  exact ⟨hi', hp⟩

lemma Test.regular (hf : Test f) : Tate.Regular (thetaStar f) :=
  ⟨periodic_thetaStar _, fun _ _ hs => (hf.unfolded _ hs).1⟩

lemma Test.zetaPair (hf : Test f) : Tate.ZetaPair (thetaStar f) (thetaStar (Thesis.hat f)) :=
  ⟨hf.regular, hf.hat.regular, _, _, hf.thetaStar_pair⟩

lemma thetaZeta_hasProd (hf : Test f) (h₀ : tensor f 0 = 0)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => ψ.localZeta v (f v) s) (ψ.thetaZeta f s) := by
  simp_rw [Hecke.thetaZeta, ← hf.thetaStar_add, h₀, add_zero]
  exact (hf.unfolded ψ hs).2

lemma thetaZeta_centered (hf : Test f) (h₀ : tensor f 0 = 0) (h₁ : tensor (hat f) 0 = 0) (s) :
    Integrable (fun t => theta f t * ψ.zetaTwist s t) (Idele.classSlice K) ∧
    AnalyticAt ℂ (ψ.thetaZeta f) s := by
  have hp := hf.thetaStar_pair
  rw [h₀, h₁] at hp
  unfold Hecke.thetaZeta
  simp_rw [← hf.thetaStar_add, h₀, add_zero]
  exact ⟨hp.center_integrable ψ hf.regular hf.hat.regular s,
    hp.center_analytic ψ hf.regular hf.hat.regular s⟩

/-- The meromorphic zeta integral. -/
def Z (f : Tests K) (ψ : Hecke K) : ℂ → ℂ :=
  Tate.completed (thetaStar f) ψ

lemma Z_nf (f : Tests K) (ψ : Hecke K) : MeromorphicNFOn (Z f ψ) univ :=
  Tate.completed_nf ..

lemma Test.Z_analytic (hf : Test f) (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (Z f ψ) s :=
  hf.zetaPair.completed_analytic ψ s hs

lemma Test.Z_order (hf : Test f) {s : ℂ} (hs : s = 0 ∨ s = 1) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (Z f 1) s :=
  hf.zetaPair.completed_order hs

lemma Test.Z_hasProd (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => ψ.localZeta v (f v) s) (Z f ψ s) := by
  rw [Z, hf.zetaPair.completed_eq ψ hs]
  exact (hf.unfolded ψ hs).2

lemma Test.Z_fe (hf : Test f) (s : ℂ) :
    Z f ψ s = Z (Thesis.hat f) ψ⁻¹ (1-s) :=
  hf.zetaPair.completed_fe ψ s

end OAI.NumberTheory.Transcendence.Arith.Thesis
