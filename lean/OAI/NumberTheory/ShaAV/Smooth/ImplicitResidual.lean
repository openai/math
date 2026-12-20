module

public import OAI.NumberTheory.ShaAV.Smooth.Residual

/-!
# Implicit solutions satisfy all residual equations

The implicit identities make parameter differentiation of substituted
polynomials correspond to the implicit vector fields on affine coordinates,
up to a unit factor. Applying this to the residual family yields vanishing
coefficient by coefficient in characteristic zero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV

section Chain
open MvPolynomial

lemma derivation_aeval_poly {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℂ R]
    (d : Derivation ℂ R R) (f : MvPolynomial ι ℂ) (z : ι → R) :
    d (aeval z f) = ∑ j, d (z j) * aeval z (pderiv j f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add f g hf hg => simp [hf, hg, mul_add, Finset.sum_add_distrib]
  | mul_X f i hf =>
    have hx : d (aeval (R := ℂ) z (X i)) = ∑ j, d (z j) * aeval (R := ℂ) z (pderiv j (X i)) := by
      simp [pderiv_X, Pi.single_apply, apply_ite (aeval (R := ℂ) z)]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hf, hx, map_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

end Chain

open MvPowerSeries
open Finsupp (single degree)

/-- A family of positive-order series, closed under partial derivatives
up to multiplication, vanishes. -/
lemma family_eq_zero {σ : Type*} (P : MvPowerSeries σ ℂ → Prop)
    (hc : ∀ f, P f → constantCoeff f = 0)
    (hd : ∀ f, P f → ∀ i, ∃ g u, P g ∧ eulerPDeriv i f = u * g)
    (f) (hf : P f) : f = 0 := by
  classical
  ext d
  rw [map_zero]
  induction d using (measure degree).wf.induction generalizing f with
  | h d ih =>
    by_cases h : d = 0
    · subst d
      simpa using hc f hf
    obtain ⟨i, hi⟩ := d.support_nonempty_iff.mpr h
    have hle : single i 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    obtain ⟨e, rfl⟩ := exists_add_of_le hle
    obtain ⟨g, u, hg, he⟩ := hd f hf i
    have hz : coeff e (eulerPDeriv i f) = 0 := by
      rw [he, coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      have hlt : degree p.2 < degree (single i 1 + e) := by
        rw [map_add, Finsupp.degree_single, ← Finset.mem_antidiagonal.mp hp, map_add]
        omega
      rw [ih _ hlt g hg, mul_zero]
    rw [coeff_eulerPDeriv, add_comm e, mul_eq_zero] at hz
    exact hz.resolve_left (by exact_mod_cast Nat.succ_ne_zero (e i))

namespace AV.Params.System

open MvPolynomial (aeval)

variable {X : AV} {p : X.Params} {x : X}

/-- Formal solution of the square system. -/
structure Solution (S : p.System x) where
  z : X.ι → MvPowerSeries (Fin X.g) ℂ
  cc : ∀ i, Aug.res (z i) = 0
  solves : ∀ i, aeval z (S.q i) = ∑ a, C (S.A i a) * MvPowerSeries.X a

namespace Solution
variable {S : p.System x} (t : S.Solution)

lemma res_aeval (f : MvPolynomial X.ι ℂ) :
    Aug.res (aeval t.z f) = f.eval 0 := by
  rw [MvPolynomial.comp_aeval_apply, show (fun i => Aug.res (t.z i)) = 0 from funext t.cc]
  simp

lemma unit_det : IsUnit (aeval t.z S.J.det) := by
  apply Aug.unit
  rw [t.res_aeval, S.eval_zero_det]
  exact one_ne_zero

lemma pderiv_aeval (f : MvPolynomial X.ι ℂ) (a : Fin X.g) :
    aeval t.z S.J.det ^ 2 * eulerPDeriv a (aeval t.z f) = aeval t.z (S.D a f) := by
  rw [derivation_aeval_poly]
  refine (S.map_D (aeval t.z).toRingHom a f (fun j => eulerPDeriv a (t.z j)) ?_).symm
  intro i
  have he : eulerPDeriv a (aeval t.z (S.q i)) = aeval t.z (MvPolynomial.C (S.A i a)) := by
    simp [t.solves, Derivation.leibniz, eulerPDeriv_X, eulerPDeriv_C, MvPowerSeries.algebraMap_apply]
  refine Eq.trans ?_ he
  rw [derivation_aeval_poly]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma vanish {f : MvPolynomial X.ι ℂ} (hf : X.Residual x f) : aeval t.z f = 0 := by
  refine family_eq_zero (fun w => ∃ g, X.Residual x g ∧ aeval t.z g = w) ?_ ?_ _ ⟨f,hf,rfl⟩
  · rintro _ ⟨g,hg,rfl⟩
    change Aug.res _ = 0
    rw [t.res_aeval, hg.eval_zero S.chart]
  · rintro _ ⟨g,hg,rfl⟩ a
    refine ⟨_, Ring.inverse (aeval t.z S.J.det ^ 2), ⟨_, S.residual_D a hg, rfl⟩, ?_⟩
    rw [← t.pderiv_aeval, ← mul_assoc, Ring.inverse_mul_cancel _ (t.unit_det.pow 2), one_mul]

lemma z_den : t.z X.den = 0 := by
  rw [← MvPolynomial.aeval_X (R := ℂ) t.z]
  apply t.vanish
  intro y hy
  simp [PV.aff, hy, S.chart]

theorem exists_arc (t : S.Solution) : ∃ ξ, p.IsArc x ξ := by
  let c := X.aff x X.den
  let R := MvPowerSeries (Fin X.g) ℂ
  let u (i : X.ι) := t.z i + algebraMap ℂ R (c i)
  have hu : u X.den = 1 := by simp [u, t.z_den, c, PV.aff, S.chart]
  have hr (i) : Aug.res (u i) = X.aff x X.den i := by simp [u, t.cc, c, R]
  have hv {d : ℕ} {f : MvPolynomial X.ι ℂ}
      (hf : f.IsHomogeneous d) (h : ∀ y, f.eval (X.coord y) = 0) : aeval u f = 0 := by
    refine (aeval_shiftPol c f t.z).symm.trans (t.vanish ?_)
    intro y _
    rw [eval_shiftPol, show c = X.aff x X.den from rfl, sub_add_cancel,
      X.eval_aff_eq_zero hf h]
  obtain ⟨ξ,hξ,he⟩ := X.exists_inf_aff x S.chart u hu hr hv
  have hz : (fun i => ξ.aff X.den i - algebraMap ℂ R (X.aff x X.den i)) = t.z := by
    funext i
    rw [he]
    exact add_sub_cancel_right _ _
  have hparams : (fun a => p.evalInf ξ a - algebraMap ℂ R (p.eval x a)) =
      (fun a => MvPowerSeries.X a) := by
    apply S.A_injective (algebraMap ℂ R)
    intro i
    have hi := S.eqn_inf i ξ (by rw [hξ]; exact S.chart)
    rw [hz, t.solves] at hi
    exact hi.symm
  exact ⟨ξ,hξ,fun a => sub_eq_iff_eq_add.mp (congrFun hparams a)⟩

end Solution
end AV.Params.System
end SAV
