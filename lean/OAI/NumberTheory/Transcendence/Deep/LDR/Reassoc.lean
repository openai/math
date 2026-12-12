module

public import OAI.NumberTheory.Transcendence.Deep.LDR.Path
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPTrunc
public import OAI.NumberTheory.Transcendence.Deep.Absolute.NIso
import OAI.NumberTheory.Transcendence.Deep.Fontaine.PC
import OAI.NumberTheory.Transcendence.Deep.Absolute.LocInput

/-!
# Reassociating the rational beta source

We give the chain isomorphism and identify its action
on cohomology with `PP.pay` on the integral locus.
-/

public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep.LDR.Reassoc

open Arith.Local PP Function

private lemma nIso_natural {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    {σ : R →+* S} (h : Inversion (p : R) σ) {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (f : M →+ N) (hf : IsBC σ f) :
    NIso p f := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  have : IsLocalization.Away (p : R) S := (Inversion.iff _).mp h
  have : IsScalarTower R S N := IsScalarTower.of_compHom _ _ _
  let l : M →ₗ[R] N := ⟨f.toAddHom, hf.map_smul⟩
  exact NIso.of_isLocalized ((isLocalizedModule_iff_isBaseChange _ S l).mpr
    (IsBC.isBaseChange hf))

open scoped nonZeroDivisors in
private lemma ratBC {p : ℕ} (hp : p ≠ 0) {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] [Module ℚ N] (f : M →+ N) (h : NIso p f) :
    IsBC (algebraMap ℤ ℚ) f := by
  have d (n : ℕ) : ((p ^ n : ℕ) : ℤ) ∈ ℤ⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact_mod_cast pow_ne_zero n hp
  refine ((isLocalizedModule_iff_isBaseChange ℤ⁰ ℚ f.toIntLinearMap).mp ?_).isBC
  constructor
  · rintro ⟨x, hx⟩
    rw [Module.End.isUnit_iff]
    change Bijective (x • · : N → N)
    simp_rw [← Int.cast_smul_eq_zsmul ℚ]
    exact IsUnit.smul_bijective (Ne.isUnit (by
      exact_mod_cast nonZeroDivisors.ne_zero hx))
  · intro y
    obtain ⟨n, x, e⟩ := h.surj y
    exact ⟨(x, ⟨_, d n⟩), (natCast_zsmul ..).trans e.symm⟩
  · intro x y e
    obtain ⟨n, e'⟩ := h.eq e
    exact ⟨⟨_, d n⟩, (natCast_zsmul ..).trans (e'.trans (natCast_zsmul ..).symm)⟩

section Group
variable (p : ℕ) [Fact p.Prime] (L : ℕ∞) (A : Type*) [AddCommGroup A] [Module ℤ_[p] A]

lemma nIso_up : NIso p (tensorUp ℚ_[p] (inc p L) (M := A)).toAddMonoidHom :=
  nIso_natural (σ := (inc p L).toRingHom)
    ((RingProfile.algebraic p).inversion L)
    _ (isBC_tensorUp ℚ_[p] (inc p L))

theorem nIso_pay (X : Cell (SchFT (Qpbar p))) (i : ℤ) :
    NIso p (pay (p := p) (X := X) (i := i) L).toAddMonoidHom :=
  nIso_up p L _

private abbrev src := PC p L ⊗[ℤ_[p]] A
private abbrev dst := TC p L ⊗[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] A)

private lemma bc : IsBC (algebraMap ℤ ℚ) (tensorUp ℚ_[p] (inc p L) (M := A)) :=
  ratBC (Fact.out : p.Prime).ne_zero _ (nIso_up ..)

private def eqv : ℚ ⊗[ℤ] src p L A ≃ₗ[ℚ] dst p L A :=
  (bc p L A).equiv

private lemma eqv_tmul (r : ℚ) (x : src p L A) :
    eqv p L A (r ⊗ₜ[ℤ] x) = r • tensorUp ℚ_[p] (inc p L) x :=
  (bc p L A).equiv_tmul _ _

private lemma eqv_nat {A B : Type*} [AddCommGroup A] [Module ℤ_[p] A]
    [AddCommGroup B] [Module ℤ_[p] B]
    (f : A →ₗ[ℤ_[p]] B) (x : ℚ ⊗[ℤ] src p L A) :
    eqv p L B (((f.baseChange (PC p L)).restrictScalars ℤ).baseChange ℚ x) =
      (f.baseChange ℚ_[p]).baseChange (TC p L) (eqv p L A x) := by
  induction x with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul q x =>
      rw [LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply, eqv_tmul, eqv_tmul,
        map_rat_smul ((f.baseChange ℚ_[p]).baseChange (TC p L)) q, tensorUp_baseChange]

end Group

open Cx

variable (p : ℕ) [Fact p.Prime]

/-! ## Extra scalar action on the étale complex -/

section Padic

variable (C : Cx) [C.Scalar ℤ_[p]] (i : ℤ)

instance coeffQp : (coeff ℤ_[p] ℚ_[p] C).Scalar ℚ_[p] where
  inst i := (inferInstance : Module ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] C.E i))
  d_smul h := map_smul ((C.dLinear ℤ_[p] h).baseChange ℚ_[p])

lemma coeffQp_smul (a b : ℚ_[p]) (x : C.E i) :
    a • coeff.mk ℤ_[p] b x = coeff.mk ℤ_[p] (a * b) x :=
  TensorProduct.smul_tmul' _ _ _

theorem flatQp : Module.Flat ℤ_[p] ℚ_[p] :=
  IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p])

private lemma toH_smul (a : ℚ_[p]) (z : ℚ_[p] ⊗[ℤ_[p]] C.H i) :
    coeff.toH ℤ_[p] ℚ_[p] C i (a • z) = a • coeff.toH ℤ_[p] ℚ_[p] C i z := by
  induction z with
  | add _ _ ih₁ ih₂ => rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]
  | tmul b x =>
      obtain ⟨x, hx, rfl⟩ := cl_surj x
      rw [TensorProduct.smul_tmul', smul_eq_mul, coeff.toH_tmul_cl _ hx, coeff.toH_tmul_cl _ hx,
        ← cl_smul _ (coeff.cycle_mk _ hx), coeffQp_smul]

/-- Cohomology base change with its linear structure over ℚp. -/
def qpEquiv :
    (ℚ_[p] ⊗[ℤ_[p]] C.H i) ≃ₗ[ℚ_[p]] (coeff ℤ_[p] ℚ_[p] C).H i :=
  have := flatQp p
  LinearEquiv.ofBijective
    ⟨(coeff.toH ℤ_[p] ℚ_[p] C i).toAddHom, toH_smul p C i⟩
    (coeff.toH_bijective ..)

lemma qpEquiv_tmul (a : ℚ_[p]) (x : C.H i) :
    qpEquiv p C i (a ⊗ₜ[ℤ_[p]] x) = (coeff.incl ℤ_[p] C a).H i x :=
  coeff.toH_tmul _ _

end Padic

variable (L : ℕ)

section General
variable {I : Type*} [Category* I]
variable (Y : I ⥤ Cx) [ScalarF ℤ_[p] Y]

instance qpF : ScalarF ℚ_[p] (cfc ℤ_[p] ℚ_[p] Y) where
  scalar X := coeffQp p (Y.obj X)
  linear g i := map_smul (((Y.map g).fLinear (linear_map (R := ℤ_[p]) Y g) i).baseChange ℚ_[p])

abbrev goalNode := cfc ℚ_[p] (TC p L) (cfc ℤ_[p] ℚ_[p] Y)

abbrev latNode := cfc ℤ_[p] (PC p L) Y

/-- The reassociation isomorphism. -/
def stretch : NatX (ratA (latNode p L Y)) (goalNode p L Y) where
  app X := {
    f i := (eqv p L ((Y.obj X).E i)).toAddEquiv.toAddMonoidHom
    comm h x := (eqv_nat p L ((Y.obj X).dLinear ℤ_[p] h) x).symm
  }
  naturality g :=
    Hom.ext fun i x => (eqv_nat p L ((Y.map g).fLinear (linear_map Y g) i) x).symm

lemma stretch_bijective (X : I) (i : ℤ) :
    Bijective (((stretch p L Y).app X).f i) :=
  (eqv p L ((Y.obj X).E i)).bijective

lemma stretch_qiso : NatX.Qiso (stretch p L Y) :=
  fun X => Hom.qiso_of_bijective _ (stretch_bijective p L Y X)

attribute [local instance] ScalarF.int

lemma stretch_tmul (r : ℚ) (m : PC p L) :
    (stretch p L Y).comp
        ((cfcIncl ℤ (latNode p L Y) r).comp (cfcIncl ℤ_[p] Y m)) =
      (cfcIncl ℚ_[p] (cfc ℤ_[p] ℚ_[p] Y) (r • inc p L m)).comp
        (cfcIncl ℤ_[p] Y (1 : ℚ_[p])) := by
  refine NatX.ext fun X => Hom.ext fun i x => ?_
  change eqv p L _ (r ⊗ₜ[ℤ] (m ⊗ₜ[ℤ_[p]] x)) = _
  rw [eqv_tmul, tensorUp_tmul, TensorProduct.smul_tmul']
  rfl

lemma stretch_of (m : PC p L) :
    (stretch p L Y).comp ((ratOf (latNode p L Y)).comp (cfcIncl ℤ_[p] Y m)) =
      (cfcIncl ℚ_[p] (cfc ℤ_[p] ℚ_[p] Y) (inc p L m)).comp
        (cfcIncl ℤ_[p] Y (1 : ℚ_[p])) := by
  simpa only [one_smul] using stretch_tmul p L Y 1 m

end General

/-! ## Identifications on cohomology -/

variable (Y : Node (SchFT (Qpbar p))) [ScalarF ℤ_[p] Y]
variable {X : Cell (SchFT (Qpbar p))} {i : ℤ}
variable (j : X.ETZ p i ≃ₗ[ℤ_[p]] (Y.obj (op X)).H i)

/-- Integral period tensor as cohomology. -/
def integral :
    PC p L ⊗[ℤ_[p]] X.ETZ p i →+ ((latNode p L Y).obj (op X)).H i :=
  ((coeff.toH ℤ_[p] (PC p L) (Y.obj (op X)) i).comp (j.toLinearMap.lTensor _)).toAddMonoidHom

lemma integral_tmul (m : PC p L) (x : X.ETZ p i) :
    integral p L Y j (m ⊗ₜ[ℤ_[p]] x) = ((cfcIncl ℤ_[p] Y m).app (op X)).H i (j x) := by
  rw [integral, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, LinearMap.lTensor_tmul]
  exact coeff.toH_tmul ..

/-- Rational étale cohomology. -/
def etale :
    X.ET p i ≃ₗ[ℚ_[p]] ((cfc ℤ_[p] ℚ_[p] Y).obj (op X)).H i :=
  (j.baseChange ℤ_[p] ℚ_[p] _ _).trans (qpEquiv p (Y.obj (op X)) i)

lemma etale_tmul (q : ℚ_[p]) (x : X.ETZ p i) :
    etale p Y j (q ⊗ₜ[ℤ_[p]] x) = ((cfcIncl ℤ_[p] Y q).app (op X)).H i (j x) := by
  rw [etale, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
  exact qpEquiv_tmul ..

/-- Target of the period comparison. -/
def target :
    TC p L ⊗[ℚ_[p]] X.ET p i →+ ((goalNode p L Y).obj (op X)).H i :=
  ((coeff.toH ℚ_[p] (TC p L) ((cfc ℤ_[p] ℚ_[p] Y).obj (op X)) i).comp
    ((etale p Y j).toLinearMap.lTensor _)).toAddMonoidHom

lemma target_et (c : TC p L) (x : X.ET p i) :
    target p L Y j (c ⊗ₜ[ℚ_[p]] x) =
      ((cfcIncl ℚ_[p] (cfc ℤ_[p] ℚ_[p] Y) c).app (op X)).H i (etale p Y j x) := by
  rw [target, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, LinearMap.lTensor_tmul]
  exact coeff.toH_tmul ..

lemma target_tmul (c : TC p L) (q : ℚ_[p]) (x : X.ETZ p i) :
    target p L Y j (c ⊗ₜ[ℚ_[p]] (q ⊗ₜ[ℤ_[p]] x)) =
      ((cfcIncl ℚ_[p] (cfc ℤ_[p] ℚ_[p] Y) c).app (op X)).H i
        (((cfcIncl ℤ_[p] Y q).app (op X)).H i (j x)) := by
  rw [target_et, etale_tmul]

lemma target_bijective : Bijective (target p L Y j) :=
  (coeff.toH_bijective ..).comp ((etale p Y j).baseChange ℚ_[p] (TC p L) _ _).bijective

lemma integral_bijective [Module.Flat ℤ_[p] (PC p L)] : Bijective (integral p L Y j) :=
  (coeff.toH_bijective ..).comp (j.baseChange ℤ_[p] (PC p L) _ _).bijective

lemma stretch_integral (u : PC p L ⊗[ℤ_[p]] X.ETZ p i) :
    ((stretch p L Y).app (op X)).H i
      (((ratOf (latNode p L Y)).app (op X)).H i (integral p L Y j u)) =
    target p L Y j (pay L u) := by
  induction u with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul m x =>
      rw [integral_tmul, pay_tmul, target_tmul]
      simpa only [NatX.comp_app, Hom.comp_H, AddMonoidHom.comp_apply] using
        congrArg (fun f => (f.app (op X)).H i (j x)) (stretch_of p L Y m)

end OAI.NumberTheory.Transcendence.Deep.LDR.Reassoc
