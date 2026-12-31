module

public import OAI.NumberTheory.Langlands.LatticeModifications.Basis
public import OAI.NumberTheory.Langlands.AbsTensor
public import OAI.NumberTheory.Langlands.PlaceFamily.TensorNorm
public import OAI.NumberTheory.Langlands.PrimeFact
import OAI.NumberTheory.Langlands.FinPlace.StrongApprox

/-!
# Local regular representation

The integral basis spreads out integrally even at bad primes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rep

open Langlands

open Matrix _root_.NumberField Module

variable (F : Type) [Field F] [NumberField F]


def coeffQ : F →ₐ[ℚ] Matrix (BI F) (BI F) ℚ :=
  Algebra.leftMulMatrix (basis F)

section

variable {k : Type} [NontriviallyNormedField k] [LocalFld k]
  {ι : Type} [Finite ι] {w : ι → Place F} [∀ i, NormedAlgebra k (w i).Comp]
  (h : PlaceFamily ℚ k w)

def coeff : (Π i, (w i).Comp) →ₐ[k] Matrix (BI F) (BI F) k :=
  Algebra.leftMulMatrix (h.basis (basis F))

lemma coeff_injective : Function.Injective (coeff F h) :=
  Algebra.leftMulMatrix_injective _

lemma coeff_algebraMap (x : F) (i j) :
    coeff F h (algebraMap F _ x) i j = algebraMap ℚ _ (coeffQ F x i j) := by
  rw [coeff, coeffQ, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    h.basis_apply, ← map_mul, h.basis_repr_algebraMap]

end

abbrev Axis (p : Nat.Primes) := Π v : AbovePrime F p, v.1.Comp
abbrev Arch := Π v : InfinitePlace F, v.Comp

abbrev coeffArch : Arch F →ₐ[ℝ] Matrix (BI F) (BI F) ℝ :=
  coeff F (realPlaceFamily F)

lemma basis_norm_le (v : FinPlace F) (i) :
    ‖algebraMap F v.Comp (basis F i)‖ ≤ 1 := by
  rw [Place.norm_algebraMap, basis, Basis.coe_reindex]
  dsimp only [Function.comp_apply]
  rw [integralBasis_apply]
  exact v.abv_int_le_one _

variable (p : Nat.Primes)

abbrev coeffP : Axis F p →ₐ[ℚ_[p.val]] Matrix (BI F) (BI F) ℚ_[p.val] :=
  coeff F (padicPlaceFamily F p)

abbrev basisP : Basis (BI F) ℚ_[p.val] (Axis F p) :=
  (padicPlaceFamily F p).basis (basis F)

lemma basisP_norm_le (i) (v) : ‖basisP F p i v‖ ≤ 1 := by
  rw [basisP, PlaceFamily.basis_apply]
  exact basis_norm_le F v.1 i

lemma repr_rat (x : 𝓞 F) (i) :
    ‖(basisP F p).repr (algebraMap F _ x) i‖ ≤ 1 := by
  rw [basisP, PlaceFamily.basis_repr_algebraMap, basis, Basis.repr_reindex_apply]
  rw [show (x:F) = algebraMap _ _ x from rfl, integralBasis_repr_apply]
  rw [← IsScalarTower.algebraMap_apply]
  exact Padic.norm_int_le_one _

lemma repr_norm_le (x : Axis F p) :
    (∀ i, ‖(basisP F p).repr x i‖ ≤ 1) ↔ ∀ v, ‖x v‖ ≤ 1 := by
  constructor
  · intro h v
    rw [← (basisP F p).sum_repr x, Finset.sum_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun i _ => ?_)
    rw [Pi.smul_apply, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h i)).trans (basisP_norm_le ..)
  · intro h i
    let w (v : AbovePrime F p) := v.1
    let f (y : Π v, integers (w v).Comp) : Axis F p := fun v => y v
    have hf : Continuous f :=
      continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v)
    have hc : Continuous (fun y => (basisP F p).repr (f y) i) :=
      ((basisP F p).coord i).continuous_of_finiteDimensional.comp hf
    let y : Π v, integers (w v).Comp := fun v => ⟨_, h v⟩
    change ‖(basisP F p).repr (f y) i‖ ≤ 1
    exact (FinPlace.denseRange_pi_int w Subtype.val_injective).induction_on y
      (isClosed_le hc.norm continuous_const) (fun z => repr_rat F p z i)

lemma coeffP_norm_le (x : Axis F p) :
    (∀ i j, ‖coeffP F p x i j‖ ≤ 1) ↔ ∀ v, ‖x v‖ ≤ 1 := by
  let b := basisP F p
  constructor
  · intro h
    have e : ⇑(b.repr x) = coeffP F p x *ᵥ b.repr 1 :=
      (by simpa only [mul_one] using! (Algebra.leftMulMatrix_mulVec_repr b x 1).symm)
    refine (repr_norm_le F p x).mp fun i => ?_
    rw [congrFun e i]
    change ‖∑ j, coeffP F p x i j * (basisP F p).repr 1 j‖ ≤ 1
    have hr := (repr_norm_le F p 1).mpr (by simp)
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun j _ =>
      (norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (h i j)).trans (hr j)))
  · intro h i j
    rw [coeffP, coeff, Algebra.leftMulMatrix_eq_repr_mul]
    refine (repr_norm_le ..).mpr (fun v => ?_) i
    rw [Pi.mul_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h v)).trans (basisP_norm_le ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Rep
