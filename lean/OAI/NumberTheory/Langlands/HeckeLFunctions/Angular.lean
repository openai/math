module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Angular.Gaussian
public import OAI.NumberTheory.Langlands.FractionalIdealOfIdele
public import OAI.NumberTheory.Langlands.GlobalDefs
public import OAI.NumberTheory.Langlands.LocalChar.ArchBase

/-!
# Angular Hecke character for Q(i)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Angular

open Langlands

open _root_.NumberField InfinitePlace
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
  (v : InfinitePlace K)

local notation "pr" => toPrincipalIdeal (𝓞 K) K

theorem principal_surj : Function.Surjective pr := by
  have := pid K
  intro I
  exact (classGroup_mk_eq_one I).mp (ClassGroup.mk_eq_one_iff.mpr
    (FractionalIdeal.isPrincipal I.val))

private theorem trivial {x : Kˣ} (hx : pr x = 1) : x ^ 4 = 1 := by
  have aux (y : Kˣ) (hy : pr y = 1) : ∃ a : 𝓞 K, (algebraMap (𝓞 K) K) a = y := by
    apply (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp
    rw [← Units.val_one, ← toPrincipalIdeal_eq_iff.mp hy]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨a,ha⟩ := aux x hx
  obtain ⟨b,hb⟩ := aux x⁻¹ (by rw [map_inv,hx,inv_one])
  have ab : a*b = 1 := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_mul, ha,hb,map_one]
    exact x.mul_inv
  let u : (𝓞 K)ˣ := ⟨a,b,ab,(mul_comm ..).trans ab⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, ← ha, ← map_pow]
  change (algebraMap (𝓞 K) K) (u ^ 4 : (𝓞 K)ˣ) = 1
  rw [unit_four, Units.val_one,map_one]

/-- Phase at infinity (before raising to -4). -/
def phase : Idele K →ₜ* ℂˣ := (LocalChar.phase v.Comp).comp (Idele.eval v.toPlace)

def xi : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* ℂˣ :=
  MonoidHom.liftOfSurjective pr principal_surj
    ⟨((phase v).toMonoidHom.comp (Idele.principal K))^4, by
      intro x hx
      rw [MonoidHom.mem_ker, MonoidHom.pow_apply, ← map_pow, trivial hx, map_one]⟩

private theorem xi_principal_aux (x : Kˣ) :
    xi v (pr x) = phase v (Idele.principal K x)^4 := by
  rw [xi, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]
  rfl

/-- The choice of orientation: which primitive fourth root is called `i`. -/
def orient : K →+* ℂ := (archEmb v.Comp).comp (algebraMap K _)

theorem xi_principal (x : Kˣ) :
    (xi v (pr x) : ℂ) = (orient v x / ‖orient v x‖)^4 := by
  rw [xi_principal_aux, Units.val_pow_eq_pow_val, phase]
  change (LocalChar.phase v.Comp ((Idele.principal K x) v.toPlace) : ℂ)^4 = _
  rw [LocalChar.coe_phase, Idele.principal_apply_val,
    orient, RingHom.comp_apply, norm_archEmb]

open scoped ComplexConjugate in
theorem xi_principal' (x : Kˣ) :
    (xi v (pr x) : ℂ) = (orient v x / conj (orient v x))^2 := by
  rw [xi_principal]
  have nz : orient v x ≠ 0 := by simp
  generalize orient v x = z at *
  have e : z / conj z = (z / ‖z‖)^2 := by
    rw [div_pow, ← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj,
      sq, mul_div_mul_left _ _ nz]
  rw [e, ← pow_mul]

def idealChar : Idele K →ₜ* ℂˣ where
  __ := (xi v).comp (Idele.ideal K)
  continuous_toFun :=
    ((Idele.isLocallyConstant_ideal K).comp (xi v)).continuous

private theorem apply_char (x : Idele K) :
    (idealChar v / phase v ^ 4) x = xi v (Idele.ideal K x) / phase v x ^ 4 := by
  rw [← ContinuousMonoidHom.pow_apply]
  rfl

/-- The angular character, in idele convention. -/
def eta : HeckeChar K :=
  IdeleClass.lift (idealChar v / phase v ^ 4) (by
    intro x
    rw [apply_char, Idele.ideal_principal, xi_principal_aux, div_self'])

theorem eta_apply (x : Idele K) :
    eta v (IdeleClass.mk K x) =
      xi v (Idele.ideal K x) / LocalChar.phase v.Comp (x v.toPlace) ^ 4 := by
  rw [eta, IdeleClass.lift_mk, apply_char]
  rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions.Angular
