module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet.DirConductor
public import OAI.NumberTheory.Langlands.HeckeChar.Euler
import OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet.Radii
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.HeckeChar.GlobalUnitary

/-!
# Euler data from primitive Dirichlet character
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet

open Langlands

open _root_.NumberField
open scoped Classical

variable (v : FinPlace ℚ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

theorem roots (h : χ.IsPrimitive) :
    (eta χ).euler.roots v = if v.p.val ∣ N then 0 else {χ v.p.val} := by
  rw [HeckeChar.euler_roots]
  split_ifs with hd
  · apply LocalChar.roots_eq_zero
    rw [← LocalChar.conductor_eq_zero, conductor_eq _ _ h]
    exact (v.p.prop.factorization_pos_of_dvd (NeZero.ne N) hd).ne'
  · have hu : ((eta χ).localComponent v.toPlace).Unramified := by
      rw [← LocalChar.conductor_eq_zero, conductor_eq _ _ h]
      exact Nat.factorization_eq_zero_of_not_dvd hd
    let u : v.Compˣ := Units.mk0 v.p.val (Nat.cast_ne_zero.mpr v.p.prop.ne_zero)
    rw [hu.roots_eq, ← hu.apply_eq_of_isUnif (π := u) (prime_unif v),
      prime_value _ _ _ rfl hd]

set_option backward.isDefEq.respectTransparency.types false in
theorem conductorNorm (h : χ.IsPrimitive) : (eta χ).conductorNorm = N := by
  simp only [HeckeChar.conductorNorm, FinPlace.q_rat, conductor_eq _ _ h]
  let f (w : FinPlace ℚ) := w.p.val
  let g (p : ℕ) := p ^ N.factorization p
  change (∏ᶠ w, g (f w)) = N
  have hf : Function.Injective f := Subtype.val_injective.comp FinPlace.p_injective
  let s := N.factorization.support
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := s.preimage f hf.injOn),
    Finset.prod_preimage f s hf.injOn g]
  · exact Nat.prod_factorization_pow_eq_self (NeZero.ne N)
  · intro p hp hnot
    have hp' := Nat.prime_of_mem_primeFactors (show p ∈ N.primeFactors by simpa [s] using hp)
    exact (hnot ⟨FinPlace.ratEquiv.symm ⟨p,hp'⟩, by simp [f]⟩).elim
  · intro w hw
    exact Finset.mem_preimage.mpr (Finsupp.mem_support_iff.mpr
      (fun e => hw (by simp [g,e])))

theorem conductor (h : χ.IsPrimitive) : (eta χ).euler.conductor = N := by
  rw [HeckeChar.euler_conductor, conductorNorm χ h, Rat.numberField_discr]
  simp

private theorem deg : absDegree arch.Comp = 1 :=
  arch.absDegree_comp.trans (InfinitePlace.mult_isReal ⟨_,Rat.isReal_infinitePlace⟩)

private theorem archEmb_eq (x : arch.Comp) : archEmb arch.Comp x = arch.ratCompEquiv x :=
  DFunLike.congr_fun (eq_archEmb_of_real deg
    (Complex.ofRealHom.comp arch.ratCompEquiv.toRingEquiv.toRingHom)
    (Complex.continuous_ofReal.comp arch.ratCompEquiv.continuous)).symm x

theorem local_arch :
    (eta χ).localComponent arch.toPlace =
    LocalChar.arch arch.Comp (if χ.Even then 0 else 1) 0 := by
  refine ContinuousMonoidHom.ext fun x => Units.ext ?_
  rw [arch_value, LocalChar.coe_arch, zero_mul, Complex.exp_zero, mul_one]
  by_cases h : χ.Even
  · rw [ite_eq_left h, zpow_zero, h, ite_self]
  have h' : χ.Odd := χ.even_or_odd.resolve_left h
  rw [ite_eq_right h, zpow_one, archEmb_eq,
    ← arch.norm_ratCompEquiv, Real.norm_eq_abs, h']
  have ne : (arch.ratCompEquiv x : ℂ) ≠ 0 := by simp
  split_ifs with hx
  · rw [abs_of_neg hx, Complex.ofReal_neg, div_neg, div_self ne]
  · rw [abs_of_nonneg (not_lt.mp hx), div_self ne]

theorem shifts : (eta χ).euler.shifts = {if χ.Even then 0 else 1} := by
  rw [EulerData.shifts, Fintype.sum_subsingleton _ arch, HeckeChar.euler_arch, local_arch,
    LocalChar.shifts, LocalChar.shift, LocalChar.param_arch, LocalChar.weight_arch, deg]
  by_cases h : χ.Even <;> norm_num [h]

theorem unitary : (eta χ).IsUnitary := by
  rw [HeckeChar.isUnitary_iff, ← HeckeChar.exponent_localComponent _ arch.toPlace,
    local_arch, LocalChar.exponent_arch, Complex.zero_re]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet
