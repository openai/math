module

public import OAI.NumberTheory.Transcendence.Geo.Theta.Model
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Compare
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaAnalytic
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Darboux

/-!
# Comparing Siegel uniformizations
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry Exponential.Siegel
open scoped Matrix.Norms.Elementwise

variable {S T : Scheme.{0}} {G : AGp S} {s : S.pt ℂ} {H : AGp T} {t : T.pt ℂ}
variable {g : ℕ} {τ : Mat g}

namespace AGp

lemma Mark.compare_lie (m : G.Mark s (Idx g)) (m' : H.Mark t (Idx g))
    (h : IsSiegel τ) (hm : m.J = C τ) (hm' : m'.J = C τ) (z) :
    m.compare m' (hm.trans hm'.symm) (m.lie h hm z) = m'.lie h hm' z :=
  m.compare_real _ _ _

lemma Mark.symm_lie_compare (m : G.Mark s (Idx g)) (m' : H.Mark t (Idx g))
    (h : IsSiegel τ) (hm : m.J = C τ) (hm' : m'.J = C τ) (v) :
    (m'.lie h hm').symm (m.compare m' (hm.trans hm'.symm) v) =
      (m.lie h hm).symm v := by
  rw [LinearEquiv.symm_apply_eq, ← compare_lie m m' h hm hm', LinearEquiv.apply_symm_apply]

lemma AbVar.exists_siegel [ExpTheory] [RiemannTheory] (h : G.AbVar) (s : S.pt ℂ) :
    ∃ (g : ℕ) (τ : Mat g) (m : G.Mark s (Idx g)), IsSiegel τ ∧ m.J = C τ := by
  obtain ⟨m, _⟩ := h.exists_mark s
  obtain ⟨F, ha, hp⟩ := m.exists_matrix h
  obtain ⟨g,P,Q,τ,h₁,h₂,_,hτ,he⟩ := siegel_normalize _ F m.J_sq ha hp
  exact ⟨g, τ, m.change P Q h₁ h₂, hτ, m.change_J_eq _ _ _ _ _ he⟩

end AGp

namespace Theta

lemma Model.fderiv_theta_pow_mem [AGp.ExpTheory] (X : Model τ qc)
    (a b : X.K) (hb : θ₀ b.val τ ≠ 0) (v : X.A.ratLie) :
    fderiv ℂ (fun z => (θχ a.val τ z / θχ b.val τ z) ^ X.d) 0
      ((X.mark.lie X.siegel X.eq).symm (X.A.extend qc v)) ∈ qbar := by
  have h : X.coord 0 b ≠ 0 := by
    rw [coord, map_zero]
    exact pow_ne_zero _ hb
  let l := (X.mark.lie X.siegel X.eq).toContinuousLinearEquiv
  have e : (fun z => (θχ a.val τ z / θχ b.val τ z) ^ X.d) =
      (fun w => X.ratio b w a) ∘ l := by
    funext z
    simp [l, ratio, coord, div_pow]
  rw [e, fderiv_comp _ (by rw [map_zero]; exact (X.analyticAt_ratio_apply h a).differentiableAt)
    (l.differentiableAt), map_zero, l.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℂ (fun w => X.ratio b w a) 0 (l (l.symm _)) ∈ qbar
  rw [l.apply_symm_apply]
  exact X.fderiv_ratio_mem h a v

lemma Model.fderiv_theta_mem [AGp.ExpTheory] (X : Model τ qc)
    (ha : IsArithmetic τ) (a b : X.K)
    (hne₁ : θ₀ a.val τ ≠ 0) (hne₂ : θ₀ b.val τ ≠ 0) (v : X.A.ratLie) :
    fderiv ℂ (fun z => θχ a.val τ z / θχ b.val τ z) 0
      ((X.mark.lie X.siegel X.eq).symm (X.A.extend qc v)) ∈ qbar := by
  have hf := ((X.siegel.analyticAt_θχ_z a.val 0).fun_div
    (X.siegel.analyticAt_θχ_z b.val 0) hne₂).differentiableAt
  have h := X.fderiv_theta_pow_mem a b hne₂ v
  rw [fderiv_fun_pow _ hf, nsmul_eq_mul, smul_apply, smul_eq_mul] at h
  have hd : (X.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr X.pos.ne'
  refine Set.mem_of_eq_of_mem (inv_mul_cancel_left₀
    (mul_ne_zero hd (pow_ne_zero (X.d-1) (div_ne_zero hne₁ hne₂))) _).symm ?_
  exact qbar.mul_mem (qbar.inv_mem (qbar.mul_mem (qbar.natCast_mem _) (pow_mem (ha a.val b.val) _))) h

theorem Derivative.assemblyStep [Algebraize] [AGp.ExpTheory] [AGp.HomTheory] :
    Derivative where
  arithmetic := by
    intro g τ h ha A hav m he a b h₁ h₂ v
    obtain ⟨X, hX⟩ := Algebraize.arithmetic h ha {a,b}
    obtain ⟨w, hw⟩ := m.compare_extend X.mark (he.trans X.eq.symm) hav X.av v
    have h := X.fderiv_theta_mem ha ⟨a,hX (by simp)⟩ ⟨b,hX (by simp)⟩ h₁ h₂ w
    rw [hw, m.symm_lie_compare X.mark X.siegel he X.eq] at h
    exact h

end Theta
end OAI.NumberTheory.Transcendence
