module

public import OAI.NumberTheory.Langlands.PerfModuleBasic
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Unramified.Finite
public import OAI.NumberTheory.Langlands.Span
public import Mathlib.RingTheory.RingHom.LocallyStandardSmooth

/-!
# Dimension shift for flat resolutions

We define flat dimension by a recursive bound, using *all* resolutions.
No invariance needed: for the key shift under scalar change, the explicit
recursive description lets us induct by passing to syzygies, reducing to
the special case of modules flat over the smaller ring.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open LinearMap TensorProduct Module

variable {R S : Type} [CommRing R] [CommRing S]

variable (R) in
/-- A bound on flat dimension, via syzygies. -/
def FD : ℕ → (M : Type) → [AddCommGroup M] → [Module R M] → Prop
  | 0, M, _, _ => Flat R M
  | n+1, M, _, _ =>
    ∀ ⦃K F : Type⦄ [AddCommGroup K] [AddCommGroup F] [Module R K] [Module R F]
      ⦃i : K →ₗ[R] F⦄ ⦃p : F →ₗ[R] M⦄, ShortSeq i p → Flat R F → FD n K

namespace FD

variable {K F M : Type} [AddCommGroup K] [AddCommGroup F] [AddCommGroup M]
  [Module R K] [Module R F] [Module R M]

lemma zero_iff : FD R 0 M ↔ Flat R M := by rw [FD]

lemma flat_iff {i : K →ₗ[R] F} {p : F →ₗ[R] M} (s : ShortSeq i p) (hm : Flat R M) :
    Flat R K ↔ Flat R F := by
  constructor
  · intro hk
    rw [Flat.iff_rTensor_preserves_injective_linearMap]
    intro N N' _ _ _ _ f hf
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hx' : p.lTensor N x = 0 := by
      apply Flat.rTensor_preserves_injective_linearMap f hf
      rw [← comp_apply, rTensor_comp_lTensor, ← lTensor_comp_rTensor, comp_apply,
        hx, map_zero, map_zero]
    obtain ⟨y,rfl⟩ := (lTensor_exact N s.exact s.surj x).mp hx'
    rw [← comp_apply, rTensor_comp_lTensor, ← lTensor_comp_rTensor, comp_apply] at hx
    have : y = 0 := by
      apply Flat.rTensor_preserves_injective_linearMap f hf
      apply lTensor_injective_of_exact_of_flat p s.surj i s.inj s.exact N'
      rw [hx,map_zero,map_zero]
    rw [this,map_zero]
  · intro hk
    rw [Flat.iff_rTensor_preserves_injective_linearMap]
    intro N N' _ _ _ _ f hf
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply lTensor_injective_of_exact_of_flat p s.surj i s.inj s.exact N
    apply Flat.rTensor_preserves_injective_linearMap f hf
    rw [← comp_apply, rTensor_comp_lTensor, ← lTensor_comp_rTensor, comp_apply,
      hx, map_zero, map_zero, map_zero]

lemma one {i : K →ₗ[R] F} {p : F →ₗ[R] M} (s : ShortSeq i p)
    (hk : Flat R K) (hf : Flat R F) : FD R 1 M := by
  rw [FD]
  intro _ _ _ _ _ _ _ _ t h
  obtain ⟨_,_,_,_,_,_,_,s,t⟩ := PerfLength.pb s t
  exact zero_iff.mpr ((flat_iff t hf).mpr ((flat_iff s h).mp hk))

end FD

variable (R S) [Algebra R S]

/-- Bound on dimension shift. -/
def FDShift (d : ℕ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M],
    Flat R M → FD S d M

namespace FDShift

variable {R S}

lemma shift [Flat R S] {d : ℕ} (h : FDShift R S d) {M : Type} [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M] {n : ℕ} (hm : FD R n M) : FD S (d+n) M := by
  induction n generalizing M with
  | zero => exact h M (FD.zero_iff.mp hm)
  | succ n ih =>
    rw [← Nat.add_assoc,FD]
    rw [FD] at hm
    intro K F _ _ _ _ i p s hf
    let := Module.compHom K (algebraMap R S)
    let := Module.compHom F (algebraMap R S)
    have : IsScalarTower R S K := ⟨fun r x y => by
      change _ = (algebraMap R S r) • (x • y)
      rw [Algebra.smul_def,mul_smul]⟩
    have : IsScalarTower R S F := ⟨fun r x y => by
      change _ = (algebraMap R S r) • (x • y)
      rw [Algebra.smul_def,mul_smul]⟩
    exact ih (hm (i := i.restrictScalars R) (p := p.restrictScalars R) s (.trans R S F))

lemma trans {T : Type} [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [Flat S T] {d e : ℕ}
    (h : FDShift R S d) (h' : FDShift S T e) : FDShift R T (e+d) := by
  intro M _ _ _ _ hm
  let := Module.compHom M (algebraMap S T)
  have : IsScalarTower S T M := ⟨fun r x y => by
    change _ = (algebraMap S T r) • (x • y)
    rw [Algebra.smul_def,mul_smul]⟩
  have : IsScalarTower R S M := ⟨fun r x y => by
    change (algebraMap S T (r • x)) • y = r • ((algebraMap S T x) • y)
    rw [← smul_assoc, Algebra.algebraMap_eq_smul_one,
      smul_assoc r x (1 : T), Algebra.algebraMap_eq_smul_one]⟩
  exact h'.shift (h M hm)

end FDShift
end OAI.NumberTheory.Langlands

end
end

/-!
# Dimension shift for a polynomial extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Polynomial TensorProduct Module

namespace FDShift

section
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
  [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

omit [Module R[X] M] [IsScalarTower R R[X] M] in
private lemma stdInd {P : R[X] ⊗[R] M → Prop}
    (add : ∀ x y, P x → P y → P (x+y)) (basis : ∀ n : ℕ, ∀ m, P ((X^n : R[X]) ⊗ₜ[R] m)) (x) :
    P x := by
  induction x with
  | add x y h g => exact add x y h g
  | tmul p m =>
    induction p using Polynomial.induction_on' with
    | add _ _ h g =>
      rw [add_tmul]
      exact add _ _ h g
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_tmul]
      exact basis _ _

variable (R M) in
private theorem presentation :
    ∃ (d : R[X] ⊗[R] M →ₗ[R[X]] R[X] ⊗[R] M) (a : R[X] ⊗[R] M →ₗ[R[X]] M), ShortSeq d a := by
  let t : M →ₗ[R] M := (X : R[X]) • LinearMap.id
  let d : R[X] ⊗[R] M →ₗ[R[X]] R[X] ⊗[R] M :=
    (X : R[X]) • LinearMap.id - t.baseChange R[X]
  let a := (LinearMap.id : M →ₗ[R] M).liftBaseChange R[X]
  have d_eq (n : ℕ) (m : M) :
      d ((X^n : R[X]) ⊗ₜ[R] m) = (X^(n+1) : R[X]) ⊗ₜ[R] m - (X^n : R[X]) ⊗ₜ[R] t m := by
    simp [d, smul_tmul',pow_succ']
  have a_s (m : M) : a (1 ⊗ₜ[R] m) = m := by simp [a]
  have ad (x) : a (d x) = 0 := by
    induction x using stdInd with
    | add _ _ h g => rw [map_add, map_add, h, g, add_zero]
    | basis n m =>
      rw [d_eq,map_sub]
      simp [a,t,pow_succ,mul_smul]
  -- Contracting homotopy
  let u : ℕ → M →ₗ[R] R[X] ⊗[R] M :=
    Nat.rec 0 fun n y => mk R R[X] M (X^n) + y.comp t
  let h := TensorProduct.lift ((basisMonomials R).constr R u)
  have h_eq (n : ℕ) (m : M) : h ((X^n : R[X]) ⊗ₜ[R] m) = u n m := by
    rw [show X^n = basisMonomials R n by simp only [coe_basisMonomials,← C_mul_X_pow_eq_monomial,
      map_one,one_mul]]
    simp only [h, lift.tmul, Basis.constr_basis]
  have hd (x) : h (d x) = x := by
    induction x using stdInd with
    | add _ _ h g => rw [map_add,map_add,h,g]
    | basis n m =>
      rw [d_eq,map_sub,h_eq,h_eq]
      exact add_sub_cancel_right _ _
  have dh (x) : d (h x) + 1 ⊗ₜ[R] a x = x := by
    induction x using stdInd with
    | add _ _ h g =>
      rw [map_add,map_add,map_add,tmul_add,add_add_add_comm,h,g]
    | basis n m =>
      induction n generalizing m with
      | zero =>
        rw [h_eq,pow_zero,a_s,show u 0 m = 0 from rfl,map_zero,zero_add]
      | succ n ih =>
        rw [← sub_add_cancel ((X^(n+1) : R[X]) ⊗ₜ[R] m) ((X^n : R[X]) ⊗ₜ[R] t m), ← d_eq, map_add, hd, map_add,
          map_add, ad, zero_add, add_assoc, ih]
  refine ⟨d,a,Function.LeftInverse.injective hd,fun x => ?_,fun m => ⟨_,a_s m⟩⟩
  constructor
  · intro hx
    exact ⟨h x, by simpa [hx] using dh x⟩
  · rintro ⟨y,rfl⟩
    exact ad y

lemma polynomial : FDShift R R[X] 1 := by
  intro M _ _ _ _ hm
  obtain ⟨_,_,s⟩ := presentation R M
  exact FD.one s inferInstance inferInstance

end

end FDShift

end OAI.NumberTheory.Langlands

end
end

/-!
# Dimension shifts under standard smooth maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Module
open scoped Polynomial

namespace FDShift

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

lemma etale [Algebra.Etale R S] : FDShift R S 0 :=
  fun M _ _ _ _ _ => FD.zero_iff.mpr (Algebra.FormallyUnramified.flat_of_restrictScalars R S M)

lemma trans_etale {d : ℕ} (h : FDShift R S d)
    (f : S →+* T) (hc : f.comp (algebraMap R S) = algebraMap R T) (hf : f.Etale) : FDShift R T d := by
  let := f.toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq' hc.symm
  have : Algebra.Etale S T := hf
  simpa only [zero_add] using h.trans (etale (S := T))

lemma equiv {d : ℕ} (h : FDShift R S d) (e : S ≃ₐ[R] T) : FDShift R T d :=
  h.trans_etale e.toAlgHom.toRingHom (RingHom.ext (e.commutes ·)) (.of_bijective e.bijective)

lemma mv (d : ℕ) : FDShift R (MvPolynomial (Fin d) R) d := by
  induction d with
  | zero => exact etale.equiv (MvPolynomial.isEmptyAlgEquiv _ _).symm
  | succ n ih =>
    simpa only [Nat.add_comm 1] using
      (ih.trans polynomial).equiv (MvPolynomial.finSuccEquiv R n).symm

lemma standard [Algebra.IsStandardSmooth R S] : ∃ d, FDShift R S d := by
  have : (algebraMap R S).IsStandardSmooth := RingHom.isStandardSmooth_algebraMap.mpr inferInstance
  obtain ⟨d,f,hc,hf⟩ := this.exists_etale_mvPolynomial
  exact ⟨d,(mv d).trans_etale f hc hf⟩

end FDShift

variable {R S M : Type} [CommRing R] [CommRing S] [AddCommGroup M]

lemma FD.perfLength [IsNoetherianRing R] [Module R M] [Module.Finite R M]
    {d : ℕ} (h : FD R d M) : PerfLength R d M := by
  induction d generalizing M with
  | zero =>
    rw [PerfLength.zero_iff]
    have := zero_iff.mp h
    have := Module.finitePresentation_of_finite R M
    exact ⟨inferInstance, Flat.projective_of_finitePresentation⟩
  | succ n ih =>
    obtain ⟨_,f,hf⟩ := Module.Finite.exists_fin' R M
    have s : ShortSeq (LinearMap.ker f).subtype f :=
      ⟨Subtype.val_injective,f.exact_subtype_ker_map,hf⟩
    rw [FD] at h
    exact .intro s (.of_instances ..) (ih (h s inferInstance))

variable (R) in
lemma perfModule_of_standard [Algebra R S] [Algebra.IsStandardSmooth R S] [IsNoetherianRing S]
    [Module R M] [Module S M] [IsScalarTower R S M] [Flat R M] [Module.Finite S M] : PerfModule S M := by
  obtain ⟨d,h⟩ := FDShift.standard (R := R) (S := S)
  exact ⟨d,(h M inferInstance).perfLength⟩

end OAI.NumberTheory.Langlands

end
end

/-!
# Perfect modules on a smooth algebra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Module TensorProduct

section Flat

variable (R S M N : Type) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

lemma flat_tensor_tower [Flat S M] [Flat R N] : Flat R (M ⊗[S] N) := by
  rw [Flat.iff_lTensor_preserves_injective_linearMap]
  intro A B _ _ _ _ f hf
  let g := AlgebraTensorModule.lTensor S N f
  have hg : Function.Injective g := Flat.lTensor_preserves_injective_linearMap f hf
  have h (x) : g.lTensor M (AlgebraTensorModule.assoc R S S M N A x) =
      AlgebraTensorModule.assoc R S S M N B (f.lTensor (M ⊗[S] N) x) := by
    induction x with
    | add _ _ h k => simp only [map_add, h, k]
    | tmul x y =>
      induction x with
      | add _ _ h k => simp only [add_tmul, map_add, h, k]
      | tmul => simp [g]
  intro x y e
  apply (AlgebraTensorModule.assoc R S S M N A).injective
  apply Flat.lTensor_preserves_injective_linearMap (M := M) g hg
  rw [h,h,e]

end Flat

variable (R : Type) [CommRing R]

lemma perfModule_of_smooth {S M : Type} [CommRing S] [Algebra R S]
    [Algebra.Smooth R S] [IsNoetherianRing S] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [Flat R M] [Module.Finite S M] : PerfModule S M := by
  have : (algebraMap R S).Smooth := RingHom.smooth_algebraMap.mpr inferInstance
  obtain ⟨s,hs,h⟩ := this.locally_isStandardSmooth
  refine .of_span hs fun x => ?_
  have : Algebra.IsStandardSmooth R (Localization.Away x.val) := by
    rw [← RingHom.isStandardSmooth_algebraMap, IsScalarTower.algebraMap_eq R S _]
    exact h x.val x.prop
  have := flat_tensor_tower R S (Localization.Away x.val) M
  exact perfModule_of_standard R

variable (k : Type) [Field k]

lemma RegCoh.of_smooth {S : Type} [CommRing S] [Algebra k S] [Algebra.Smooth k S] :
    RegCoh S := by
  intro M _ _ _
  let := Module.compHom M (algebraMap k S)
  have : IsScalarTower k S M := ⟨fun r x y => by
    change _ = (algebraMap k S r) • (x • y)
    rw [Algebra.smul_def,mul_smul]⟩
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  exact perfModule_of_smooth k

end OAI.NumberTheory.Langlands
