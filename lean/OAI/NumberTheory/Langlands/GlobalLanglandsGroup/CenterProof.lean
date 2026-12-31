module

import OAI.NumberTheory.Langlands.ParamRoots
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Centering
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardAb.Ab
public import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Result
import OAI.NumberTheory.Langlands.Param.ArchWeights
import OAI.NumberTheory.Langlands.ArchUnitary
import OAI.NumberTheory.Langlands.ArchFactors
import OAI.NumberTheory.Langlands.LocalWeil.ClassArch
import OAI.GroupTheory.Langlands.TopAb
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KChar
import OAI.NumberTheory.Langlands.UOpsOps

/-! Stationarity on pure time and vanishing eta residue. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Analysis.Langlands GroupTheory.Langlands Langlands

open _root_.NumberField Langlands.LocalWeil Complex
open scoped NNReal

private def posRad (y : ℝ) : ℂˣ := Units.mk0 (Real.exp y : ℂ) (by simp)

private def imag : Multiset ℂ →+ ℝ where
  toFun s := (s.map Complex.im).sum
  map_zero' := by simp
  map_add' := by simp

section Arch
open Langlands.ArchBlock
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]


set_option backward.isDefEq.respectTransparency.types false in
private lemma imag_shifts (b : ArchBlock) :
    imag b.shifts = b.degree * (b.dim : ℝ) * b.exponent.im := by
  cases b <;> simp [imag, shifts, ArchBlock.degree, dim, exponent] <;> ring

private lemma rad_weight (a) (y : ℝ) :
    weightChar a (posRad y) = exp (a.2 * (2 * y)) := by
  simp [weightChar, posRad]

open Langlands.Param

private lemma det_rad (P : Param (LocalWeil K)) (hu : P.Unitary) (y : ℝ) :
    P.det (ofComplex K (posRad (absDegree K * y / 2))) =
    exp (I * y * imag P.shifts) := by
  induction P using arch_induction with
  | zero => simp
  | add P Q i j =>
    rw [unitary_add] at hu
    simp [i hu.1, j hu.2, mul_add, exp_add]
  | block b hd =>
    rw [← prod_roots, roots_ofComplex, weights_param_archEmb hd]
    have e (a) (ha : a ∈ b.weights) :
        weightChar a (posRad (absDegree K * y / 2)) =
          exp (b.exponent * (2 * (absDegree K * (y:ℂ) / 2))) := by
      rw [rad_weight, b.snd_of_mem_weights ha]
      push_cast
      rfl
    rw [Multiset.map_congr rfl e, Multiset.map_const', card_weights, Multiset.prod_replicate,
      shifts_param hd, imag_shifts, hd, ← exp_nat_mul]
    have he : b.exponent.im * I = b.exponent := by
      rw [← zero_add ((b.exponent.im:ℂ) * I), ← ofReal_zero, ← show b.exponent.re = 0 from
        (unitary_param hd).mp hu, re_add_im]
    push_cast
    congr 1
    linear_combination -b.dim * absDegree K * y * he

private def rad (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] (y : ℝ) :=
  ofComplex K (posRad (absDegree K * y / 2))

private lemma emb_rad (y : ℝ) :
    archEmb K (classGeom K (rad K y)) = Real.exp y := by
  rcases absDegree_arch K with h|h
  · rw [rad, archEmb_classGeom_real h, h]
    simp [posRad, -ofReal_exp, ← Real.exp_add]
  · rw [rad, archEmb_classGeom_complex h, h]
    simp [posRad]

end Arch

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

private lemma scalar (v : InfinitePlace F) (y : ℝ) (x : ℝ≥0ˣ) (hx : (x : ℝ) = Real.exp y) :
    classGeom v.Comp (rad v.Comp y) = Idele.scalarAt v x := by
  apply Units.ext
  apply (archEmb v.Comp).injective
  rw [emb_rad, Idele.scalarAt_val, hx]
  exact (archEmb_realHom v.Comp _).symm

variable (K ι) in
private lemma exists_rad [Stabilizers K] [FullLocal K] [HasPicard K]
    [Picard K] [FullLocalPicard K] (y : ℝ) :
    ∃ t, ∏ v : InfinitePlace F,
        picardGeom K ι ((Prolong.std K ι v).locInf (rad v.Comp y)) =
      picardGeom K ι (t,1) := by
  let a : ℝ≥0 := ⟨Real.exp y, by positivity⟩
  let x := Units.mk0 a ((show 0 < a from Real.exp_pos _).ne')
  refine ⟨(negLogEquiv (x ^ Idele.archDegree F))⁻¹, ?_⟩
  conv_rhs =>
    rw [picardGeom_apply, Picard.split, map_inv, inv_inv,
      ← IdeleClass.mk_sectionTime, Idele.sectionTime_apply, negLogEquiv.symm_apply_apply,
      Idele.split_apply', Idele.archScalar_apply, map_prod]
  apply Finset.prod_congr rfl
  intro v _
  rw [picardGeom_apply, FullLocalPicard.picard_inf, ← map_inv, ← classGeom_apply,
    IdeleClass.mk_single, scalar v _ _]
  rw [rpowHom_val, Units.val_pow_eq_pow_val,
    NNReal.pow_rpow_inv_natCast _ (Idele.archDegree_pos F).ne']
  rfl

private lemma det_still {X : URep.Class (ZF K ι)} (h : Still X) (t) :
    X.toParam.det (t,1) = 1 := by
  let f := ContinuousMonoidHom.inl (Multiplicative ℝ) (KF K ι)
  have e : X.comp f = X.comp 1 := by
    apply URep.Class.char_injective
    funext s
    rw [URep.Class.char_comp, URep.Class.char_comp]
    simpa [f] using h s
  have := congrArg (fun Y => URep.Class.det Y t) e
  rw [URep.Class.det_toParam]
  simpa [f] using this

set_option backward.isDefEq.respectTransparency.types false in
private lemma prod_det {X : URep.Class (ZF K ι)} [Stabilizers K] [FullLocal K]
    [HasPicard K] [Picard K] [PicardAb K] [FullLocalPicard K]
    (h : Still X) (y : ℝ) :
    exp (I * y * imag X.euler.shifts) = 1 := by
  obtain ⟨t,ht⟩ := exists_rad K ι y
  replace ht := congrArg ((PicardAb.geom (K := K) ι).lift X.toParam.detUnit) ht
  simp only [map_prod, IsTopAb.lift_apply] at ht
  apply congrArg (Units.coeHom ℂ) at ht
  simp only [map_prod, Units.coeHom_apply, Param.coe_detUnit, det_still h] at ht
  rw [← ht, EulerData.shifts, map_sum, ofReal_sum, Finset.mul_sum, exp_sum]
  apply Finset.prod_congr rfl
  intro v _
  rw [URep.Class.euler, Param.fullEuler_arch,
    ← det_rad _ (X.unitary_toParam.comp _), Param.det_comp]
  rfl

private lemma zero_of_exp (r : ℝ) (h : ∀ y : ℝ, exp (I * y * r) = 1) : r = 0 := by
  by_contra hr
  specialize h (Real.pi / r)
  have h' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [ofReal_div, mul_assoc, div_mul_cancel₀ _ h', mul_comm, exp_pi_mul_I] at h
  norm_num at h

open Langlands.URep.Class

private lemma still_dual {X : URep.Class (ZF K ι)} (h : Still X) : Still X.dual := by
  intro t
  simpa using h t⁻¹

variable (K ι) [Stabilizers K] [FullLocal K] [HasPicard K] [Picard K] [PicardAb K]
  [FullLocalPicard K] [HasCoeff K]

public theorem centering (f : Forward.Result K) : Centering K ι where
  shifts h := zero_of_exp _ (prod_det h)
  dual := still_dual
  mul h k t := by simp [h t, k t]
  fixed {X} h t := by
    have hx : X.ρ (t,1) = 1 := (Kernel.rho_one_iff ..).mpr (by simpa using h t)
    rw [URep.act_apply, hx, ← map_one X.ρ, ← X.act_apply, map_one]
  coeff J h := by
    induction J using Multiset.induction with
    | empty => intro t; simp
    | cons p J ih =>
      simp only [Multiset.mem_cons, forall_eq_or_imp] at h
      have hs : Still (xRep K ι p.cusp) :=
        fun t => (Kernel.rho_one_iff ..).mp ((f.main ι p.cusp).centered h.1 t)
      have hc : Still (coeff K ι p.cusp) := by simpa [xRep] using still_dual hs
      intro t
      simp [hc t, ih h.2 t]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
