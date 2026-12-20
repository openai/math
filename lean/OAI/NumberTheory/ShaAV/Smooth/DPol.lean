module

public import OAI.NumberTheory.ShaAV.Smooth.Tangent
public import OAI.NumberTheory.ShaAV.PV.Coord
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Differential identities and finite tangent tests
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV

section
open MvPolynomial
variable {σ : Type*} [Fintype σ] (f g : MvPolynomial σ ℂ) (z v : σ → ℂ)

lemma dPol_zero : dPol 0 z v = 0 := by
  simp [dPol_apply]

lemma dPol_C (c : ℂ) : dPol (C c) z v = 0 := by
  simp [dPol_apply]

lemma dPol_X (i : σ) : dPol (X i) z v = v i := by
  classical
  simp [dPol_apply, pderiv_X, Pi.single_apply, apply_ite (eval z)]

lemma dPol_add : dPol (f + g) z v = dPol f z v + dPol g z v := by
  simp [dPol_apply, mul_add, Finset.sum_add_distrib]

lemma dPol_sub : dPol (f - g) z v = dPol f z v - dPol g z v := by
  simp [dPol_apply, mul_sub, Finset.sum_sub_distrib]

lemma dPol_mul : dPol (f * g) z v = f.eval z * dPol g z v + g.eval z * dPol f z v := by
  simp only [dPol_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add]
  ac_rfl

lemma dPol_smul_point {f : MvPolynomial σ ℂ} {d : ℕ} (hf : f.IsHomogeneous d) (c : ℂ) :
    dPol f (c • z) v = c ^ (d-1) * dPol f z v := by
  rw [dPol_apply, dPol_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hf.pderiv.eval_smul, mul_left_comm]

lemma dPol_vanish_of_mem_span {s : Set (MvPolynomial σ ℂ)}
    (hs : ∀ p ∈ s, p.eval z = 0 ∧ dPol p z v = 0) (hf : f ∈ Ideal.span s) :
    f.eval z = 0 ∧ dPol f z v = 0 := by
  induction hf using Submodule.span_induction with
  | mem p hp => exact hs p hp
  | zero => simp [dPol_zero]
  | add _ _ _ _ hp hq => simp [hp, hq, dPol_add]
  | smul a p _ hp => simp [smul_eq_mul, hp, dPol_mul]

end

namespace PV

/-- A generating set of homogeneous equations suffices to test tangent vectors. -/
lemma mem_tangent_of_generators (X : PV) {s : Set (MvPolynomial X.ι ℂ)}
    (hs : Ideal.span s = X.I)
    (hh : ∀ p ∈ s, ∃ d, p.IsHomogeneous d)
    {x : X} {i : X.ι} {v : X.ι → ℂ} :
    v ∈ X.tangent x i ↔ v i = 0 ∧ ∀ p ∈ s, dPol p (X.coord x) v = 0 := by
  have hz (p) (hp : p ∈ s) (y : X) : p.eval (X.coord y) = 0 := by
    have h : p ∈ X.I := hs ▸ Ideal.subset_span hp
    simp only [PV.I, Ideal.mem_iInf, RingHom.mem_ker] at h
    simpa using h y 1
  rw [X.mem_tangent, and_congr_right_iff]
  intro _
  constructor
  · intro h p hp
    obtain ⟨d, hd⟩ := hh p hp
    exact h d p hd (hz p hp)
  · intro h d f hf hv
    have hf' : f ∈ Ideal.span s := by
      rw [hs]
      simp only [PV.I, Ideal.mem_iInf, RingHom.mem_ker, hf.eval_smul, hv, mul_zero, implies_true]
    exact (dPol_vanish_of_mem_span f _ _ (fun p hp => ⟨hz p hp x, h p hp⟩) hf').2

end PV
end SAV
