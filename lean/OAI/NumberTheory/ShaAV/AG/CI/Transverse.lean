module

public import OAI.NumberTheory.ShaAV.AG.CI.Basic
public import OAI.NumberTheory.ShaAV.PV.Forms
import OAI.NumberTheory.ShaAV.Smooth.DPol

/-!
# Independence of transversality of representatives and charts
-/

public section

namespace SAV.PV

open MvPolynomial

variable (X : PV) {ι : Type*} {d : ℕ} {x : X} {k : X.ι}
  {f : ι → X → ℂ} {P : ι → MvPolynomial X.ι ℂ}

/-- Differentiation on tangent vectors respects equality as forms. -/
lemma dPol_congr {p q : MvPolynomial X.ι ℂ} (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
    (he : X.ev p = X.ev q) {v} (hv : v ∈ X.tangent x k) :
    dPol p (X.coord x) v = dPol q (X.coord x) v := by
  have hz := (X.mem_tangent.mp hv).2 d (p - q) (hp.sub hq) (fun y => by
    rw [← X.ev_apply, map_sub, he, sub_self, Pi.zero_apply])
  rwa [dPol_sub, sub_eq_zero] at hz

/-- Test transversality using chosen representatives. -/
lemma transverseAt_iff (hP : ∀ i, (P i).IsHomogeneous d) (he : ∀ i, X.ev (P i) = f i) :
    X.TransverseAt x d f ↔
      ∀ v ∈ X.tangent x (X.lead x), (∀ i, dPol (P i) (X.coord x) v = 0) → v = 0 := by
  refine ⟨fun h => h P hP he, fun h Q hQ hQe v hv hd => h v hv fun i => ?_⟩
  rw [X.dPol_congr (hP i) (hQ i) (by rw [he,hQe]) hv, hd]

private lemma dPol_radial {p : MvPolynomial X.ι ℂ} (hp : p.IsHomogeneous d)
    (he : eval (X.coord x) p = 0) :
    dPol p (X.coord x) (X.coord x) = 0 := by
  simpa [dPol_apply, he] using congrArg (eval (X.coord x)) hp.sum_X_mul_pderiv

private lemma change_chart (hP : ∀ i, (P i).IsHomogeneous d)
    (hv : ∀ i, eval (X.coord x) (P i) = 0)
    {j : X.ι} (hj : X.coord x j ≠ 0) (hk : X.coord x k ≠ 0)
    (h : ∀ v ∈ X.tangent x j, (∀ i, dPol (P i) (X.coord x) v = 0) → v = 0) :
    ∀ v ∈ X.tangent x k, (∀ i, dPol (P i) (X.coord x) v = 0) → v = 0 := by
  intro v vt vd
  obtain ⟨vk, vh⟩ := X.mem_tangent.mp vt
  let c := v j / X.coord x j
  have he : v = c • X.coord x := by
    rw [← sub_eq_zero]
    refine h _ (X.mem_tangent.mpr ⟨?_, fun d p hp hh => ?_⟩) (fun i => ?_)
    · simp [c, hj]
    · rw [map_sub, map_smul, vh d p hp hh, X.dPol_radial hp (hh x), smul_zero, sub_self]
    · rw [map_sub, map_smul, vd i, X.dPol_radial (hP i) (hv i), smul_zero, sub_self]
  rw [he, Pi.smul_apply, smul_eq_mul] at vk
  rw [he, (mul_eq_zero.mp vk).resolve_right hk, zero_smul]

/-- Test transversality at a zero in any chart containing it. -/
lemma transverseAt_iff_chart (hP : ∀ i, (P i).IsHomogeneous d)
    (he : ∀ i, X.ev (P i) = f i) (hx : x ∈ zeros f) (hk : X.coord x k ≠ 0) :
    X.TransverseAt x d f ↔
      ∀ v ∈ X.tangent x k, (∀ i, dPol (P i) (X.coord x) v = 0) → v = 0 := by
  have hj : X.coord x (X.lead x) ≠ 0 := by simp
  have hv (i) : eval (X.coord x) (P i) = 0 := by rw [← X.ev_apply, he, hx i]
  rw [X.transverseAt_iff hP he]
  exact ⟨X.change_chart hP hv hj hk, X.change_chart hP hv hk hj⟩

end SAV.PV
