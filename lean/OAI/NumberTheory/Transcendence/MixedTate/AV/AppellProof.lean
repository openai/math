module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Appell
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Atiyah
public import OAI.NumberTheory.Transcendence.MixedTate.AV.JetConnection
import OAI.NumberTheory.Transcendence.MixedTate.AV.ThetaNormalize

/-!
# Existence of theta frames and compatible de Rham pairing

The horizontal frame has multipliers exp κ up to constants.
Extending κ real-linearly, its real part is symmetric because
period shifts commute. Thus κ = H + B with H Hermitian and B
complex symmetric bilinear. We normalize to theta form.

The jet extension pairing on periods gives exactly the corresponding
alternating period pairing, so provides the requested DRPair when
we start with a positive-H bundle.
-/

public section
open CategoryTheory AlgebraicGeometry
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.AGp
open Analytic

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    (k : V →ₗ[ℝ] V →ₗ[ℂ] ℂ)

lemma split_hermitian (h : ∀ v w, (k v w).re = (k w v).re) :
    ∃ (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ), (∀ v w, B v w = B w v) ∧
      ∀ v w, conj (k v w - B v w) = k w v - B w v := by
  let f (v) := (2 : ℂ)⁻¹ • (k v - Complex.I • k (Complex.I • v))
  have facts (v w : V) :
      f v w = f w v ∧ conj (k v w - f v w) = k w v - f w v := by
    have h₀ := h v w
    have h₁ := h (Complex.I • v) w
    have h₂ := h v (Complex.I • w)
    have h₃ := h (Complex.I • v) (Complex.I • w)
    simp only [map_smul, smul_eq_mul, Complex.I_mul_re] at h₁ h₂ h₃
    constructor <;> apply Complex.ext <;> norm_num [f] <;> linarith
  let B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ :=
    { toFun := f
      map_add' := fun x y => LinearMap.ext fun z => by
        rw [(facts ..).1,map_add,(facts z x).1,(facts z y).1]; rfl
      map_smul' := fun a x => LinearMap.ext fun z => by
        rw [(facts ..).1,map_smul,(facts z x).1]; rfl }
  exact ⟨B, fun v w => (facts v w).1, fun v w => (facts v w).2⟩

end

variable [ExpTheory] {k : Type} [Field k] {A : AGp (Sp k)} {s : (Sp k).pt ℂ}
    {L : A.alg.X.Line}

lemma theta_of_multipliers (h : A.AbVar)
    (p : A.Lie s → ℂˣ) (hp : ∀ z, LineHol A.alg L (A.expAlg s) p z) (hp₀ : p 0 = 1)
    (K : A.Lie s →ₗ[ℝ] A.Lie s →ₗ[ℂ] ℂ)
    (hs : ∀ z, ∀ v ∈ A.lattice s, p (z+v) = p z * p v * expU (K v z)) :
    ∃ T : A.Theta s L, ∀ v w, T.H v w - T.H w v = K v w - K w v := by
  let r := LinearMap.mk₂ ℝ (fun v w => (K v w).re)
    (by simp) (by simp) (by simp) (by simp)
  have sym : r = r.flip := by
    refine LinearMap.ext_on (h.span_lattice s) fun v hv =>
      LinearMap.ext_on (h.span_lattice s) fun w hw => ?_
    have e : expU (K v w) = expU (K w v) := by
      apply mul_left_cancel (a := p w * p v)
      rw [← hs _ _ hv,mul_comm (p w),← hs _ _ hw,add_comm]
    change (K v w).re = (K w v).re
    rw [← logU_expU,← logU_expU,e]
  obtain ⟨B,b,hB⟩ := split_hermitian K (fun v w => DFunLike.congr_fun (DFunLike.congr_fun sym v) w)
  let q v := (2 : ℂ)⁻¹ * B v v
  have hq (z) : HolAt q z := by
    have a : AnalyticAt ℂ (fun v => B v v) z := by
      let B' := (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B).toContinuousLinearMap
      exact (B'.analyticAt_bilinear _).comp (analyticAt_id.prod analyticAt_id)
    exact regAt_const.mul (holAt_iff.mpr a)
  obtain ⟨_,T,hT,-⟩ := Theta.normalize h (K - B.restrictScalars ℝ) hB
    (fun z => p z / expU (q z))
    (fun z => (hp z).div_fun ((hol_expU _).comp (hq z))) (by simp [q,hp₀]) (by
      intro z v hv
      have eq : q (z+v) = q z + q v + B v z := by simp [q,b z v]; ring
      simp only [eq,hs _ _ hv,expU_add,LinearMap.sub_apply,
        LinearMap.restrictScalars_apply,expU_sub]
      rw [div_mul_div_comm,div_mul_div_comm])
  refine ⟨T,fun v w => ?_⟩
  simp [hT,b v w]

namespace JetExtension

variable (J : A.JetExtension L)

lemma exists_theta_κ (h : A.AbVar) (s : (Sp k).pt ℂ) :
    ∃ T : A.Theta s L, ∀ v w : A.lattice s,
      J.κ s v w - J.κ s w v = T.H v w - T.H w v := by
  obtain ⟨p,hp,hp₀,hs⟩ := J.exists_frame h s
  obtain ⟨K,hK⟩ := extend_lattice h (J.κ s)
  obtain ⟨T,hT⟩ := theta_of_multipliers h p hp hp₀ K (fun z v hv => by
    simpa only [← hK] using hs z ⟨v,hv⟩)
  exact ⟨T,fun v w => by rw [hT,hK,hK]⟩

lemma κ_herm (h : A.AbVar) (v w : A.lattice s) :
    J.κ s v w - J.κ s w v = A.herm s L v w - A.herm s L w v := by
  obtain ⟨T,hT⟩ := J.exists_theta_κ h s
  rw [hT,T.H_eq h]

lemma form_lattice (h : A.AbVar) (v w : J.E.lattice s) :
    J.form s v w = tatePeriod * A.curv s L (J.p.d s v) (J.p.d s w) := by
  change _ = tatePeriod * A.curv s L (J.p.dZ s v) (J.p.dZ s w)
  rw [← herm_sub,← J.κ_herm h, κ_dZ, κ_dZ, LinearMap.neg_apply, LinearMap.neg_apply,
    neg_sub_neg]
  rfl

lemma form_latticeQ (h : A.AbVar) (v w : J.E.latticeQ s) :
    J.form s v w = tatePeriod * A.curv s L (J.p.d s v) (J.p.d s w) := by
  obtain ⟨m,hm,hv⟩ := mem_latticeQ.mp v.property
  obtain ⟨n,hn,hw⟩ := mem_latticeQ.mp w.property
  have e := J.form_lattice h ⟨_,hv⟩ ⟨_,hw⟩
  simp only [map_nsmul, LinearMap.smul_apply] at e
  simp only [nsmul_eq_mul, Complex.ofReal_mul,Complex.ofReal_natCast] at e
  apply mul_left_cancel₀ (show (m : ℂ) * n ≠ 0 by exact_mod_cast mul_ne_zero hm.ne' hn.ne')
  linear_combination e

/-- For a positive-H bundle the jet construction gives a
de Rham pairing corresponding to the Riemann form. -/
noncomputable def drPair (h : A.AbVar) {T : A.Theta s L} (p : T.Positive) :
    DRPair (T.riemann h p) J.vec where
  form := J.form s
  alt _ := sub_self _
  defined v w := ⟨_, (J.form_extend v w).symm⟩
  period v w := J.form_latticeQ h v w

end JetExtension

end OAI.NumberTheory.Transcendence.AGp

namespace OAI.NumberTheory.Transcendence.AGp

theorem AppellTheory.assemblyStep [ExpTheory] : AppellTheory where
  exists_theta h s L := by
    obtain ⟨J⟩ := h.jetExtension L
    obtain ⟨T,-⟩ := J.exists_theta_κ h s
    exact ⟨T⟩

theorem AtiyahTheory.assemblyStep [ExpTheory] [AppellTheory] : AtiyahTheory where
  exists_package h s := by
    obtain ⟨L,T,hT⟩ := exists_positive h s
    obtain ⟨J⟩ := h.jetExtension L
    exact ⟨J.vec,T.riemann h hT,dim_coLie _,⟨J.drPair h hT⟩⟩

end OAI.NumberTheory.Transcendence.AGp
