module

public import OAI.NumberTheory.Langlands.BZ.Central
public import OAI.NumberTheory.Langlands.BZ.HermDual
public import OAI.NumberTheory.Langlands.BZ.BasicTheory
import OAI.NumberTheory.Langlands.SmRep.DualLength
import OAI.NumberTheory.Langlands.SmRep.Unitary
import OAI.NumberTheory.Langlands.SmRep.TwistDual
import OAI.NumberTheory.Langlands.SmRep.TwistTensor
import OAI.NumberTheory.Langlands.SmRep.TwistBasic
import OAI.NumberTheory.Langlands.SmRep.Conjugate

/-!
# Twists and duals on GL irreducibles

Results on duals here use `[BasicTheory K]`; results on twists do not.
Here successive twists combine as for a *right* action, so
`SmRep.detTwist_detTwist` gives product in the other order than
`SmRep.twist_twist`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open scoped ComplexConjugate
variable {K : Type} [NontriviallyNormedField K] {n : ℕ} {π : SmRep (MGL n K)}

lemma Cuspidal.conjugate (hπ : Cuspidal π) : Cuspidal π.conjugate := by
  intro a b h ha hb L hL
  let L' : π →ₗ[ℂ] ℂ := (starLinearEquiv ℂ).toLinearMap.comp
    (L.comp π.unbar.symm.toLinearMap)
  have hs : L' = 0 := by
    apply hπ a b h ha hb
    intro u hu v
    obtain ⟨w, rfl⟩ := π.unbar.surjective v
    change conj (L (π.unbar.symm _)) = conj (L (π.unbar.symm _))
    rw [← SmRep.unbar_ρ, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hL u hu]
  ext v
  obtain ⟨w, rfl⟩ := π.unbar.symm.surjective v
  exact (map_eq_zero conj).mp (DFunLike.congr_fun hs w)

@[simp] lemma detChar_one : detChar (n := n) (K := K) 1 = 1 :=
  ContinuousMonoidHom.ext fun _ => rfl

lemma detChar_mul (χ η : LocalChar K) :
    detChar (n := n) (χ * η) = detChar χ * detChar η :=
  ContinuousMonoidHom.ext fun _ => rfl

@[simp] lemma detChar_inv (χ : LocalChar K) :
    detChar (n := n) χ⁻¹ = (detChar χ)⁻¹ :=
  ContinuousMonoidHom.ext fun _ => rfl

namespace Irr

lemma conjugate_ofRep (hπ : π.Irred) :
    (ofRep π).conjugate = ofRep π.conjugate :=
  ofRep_congr (isIso_ofRep hπ).conjugate

variable (x : Irr K)

lemma rep_conjugate : x.conjugate.rep.IsIso x.rep.conjugate :=
  isIso_ofRep x.irred.conjugate

lemma repAt_conjugate (h : x.rank = n) :
    (x.conjugate.repAt h).IsIso (x.repAt h).conjugate := by
  subst n; exact rep_conjugate x

@[simp] lemma conjugate_conjugate : x.conjugate.conjugate = x :=
  ext rfl (x.conjugate.rep_conjugate.trans
    (x.rep_conjugate.conjugate.trans x.rep.conjugateConjugate.isIso))

lemma conjugate_injective : Function.Injective (conjugate (K := K)) :=
  Function.Involutive.injective conjugate_conjugate

lemma cuspidal_conjugate (h : Cuspidal x.rep) : Cuspidal x.conjugate.rep :=
  x.rep_conjugate.bz_cuspidal_iff.mpr h.conjugate

@[simp] lemma cuspidal_conjugate_iff : Cuspidal x.conjugate.rep ↔ Cuspidal x.rep :=
  ⟨fun h => by
    have h' := x.conjugate.cuspidal_conjugate h
    rwa [conjugate_conjugate] at h',
   x.cuspidal_conjugate⟩

lemma unitary_conjugate (h : x.rep.Unitarizable) : x.conjugate.rep.Unitarizable :=
  x.rep_conjugate.unitarizable_iff.mpr h.conjugate

variable [LocalFld K]

@[simp] lemma coe_central_conjugate (a : Kˣ) :
    (x.conjugate.central a : ℂ) = conj (x.central a : ℂ) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : x.rep)
  obtain ⟨w, rfl⟩ := x.rep.unbar.surjective v
  have hc := x.conjugate.hasCentral.of_iso x.rep_conjugate
  apply (starRingEnd ℂ).injective
  rw [starRingEnd_self_apply]
  apply smul_left_injective ℂ hv
  dsimp only
  rw [← x.rho_scalar, ← map_smulₛₗ, ← hc, SmRep.unbar_ρ]
  rfl

@[simp] lemma slope_conjugate : x.conjugate.slope = x.slope := by
  have h : x.conjugate.central.exponent = x.central.exponent :=
    LocalChar.exponent_eq fun a => by rw [coe_central_conjugate, Complex.norm_conj, LocalChar.norm_apply]
  rw [slope, slope, h, rank_conjugate]

end Irr

variable [LocalFld K] [IsUltrametricDist K]

lemma _root_.OAI.NumberTheory.Langlands.SmRep.Irred.detTwist (hπ : π.Irred) (χ : LocalChar K) :
    (π.detTwist χ).Irred :=
  hπ.twist _

@[simp] lemma _root_.OAI.NumberTheory.Langlands.SmRep.irred_detTwist_iff (χ : LocalChar K) :
    (π.detTwist χ).Irred ↔ π.Irred :=
  SmRep.irred_twist_iff _

lemma _root_.OAI.NumberTheory.Langlands.SmRep.IsIso.detTwist {σ : SmRep (MGL n K)} (h : π.IsIso σ)
    (χ : LocalChar K) :
    (π.detTwist χ).IsIso (σ.detTwist χ) :=
  h.twist _

lemma Cuspidal.detTwist (hπ : Cuspidal π) (χ : LocalChar K) : Cuspidal (π.detTwist χ) := by
  intro a b h ha hb L hL
  apply hπ a b h ha hb L
  intro u hu v
  have hd : MGL.det u = 1 := Blocks.det_of_mem_unipotent _ hu
  specialize hL u hu v
  rw [SmRep.detTwist_ρ, hd, map_one, Units.val_one, one_smul] at hL
  exact hL

@[simp] lemma _root_.OAI.NumberTheory.Langlands.SmRep.detTwist_one (π : SmRep (MGL n K)) :
    π.detTwist 1 = π := by rw [SmRep.detTwist, detChar_one, SmRep.twist_one]

lemma _root_.OAI.NumberTheory.Langlands.SmRep.detTwist_detTwist (π : SmRep (MGL n K)) (χ η : LocalChar K) :
    (π.detTwist χ).detTwist η = π.detTwist (χ * η) := by
  simp only [SmRep.detTwist, detChar_mul]
  rw [SmRep.twist_twist, mul_comm]

@[simp] lemma cuspidal_detTwist_iff (χ : LocalChar K) :
    Cuspidal (π.detTwist χ) ↔ Cuspidal π :=
  ⟨fun h => by simpa [SmRep.detTwist_detTwist] using h.detTwist χ⁻¹, fun h => h.detTwist χ⟩

namespace Irr

open Langlands

lemma twist_ofRep (hπ : π.Irred) (χ : LocalChar K) :
    (ofRep π).twist χ = ofRep (π.detTwist χ) :=
  ofRep_congr ((isIso_ofRep hπ).detTwist _)

variable (x : Irr K)

lemma rep_twist (χ : LocalChar K) :
    (x.twist χ).rep.IsIso (x.rep.detTwist χ) :=
  isIso_ofRep (x.irred.detTwist _)

lemma rep_nu (s : ℂ) : (x.nu s).rep.IsIso (x.rep.detTwist (.normPow K s)) := x.rep_twist _

lemma repAt_twist (h : x.rank = n) (χ : LocalChar K) :
    ((x.twist χ).repAt h).IsIso ((x.repAt h).detTwist χ) := by
  subst n; exact rep_twist x χ

@[simp] lemma twist_one : x.twist 1 = x := by
  rw [twist, SmRep.detTwist_one, ofRep_rep]

lemma twist_twist (χ η : LocalChar K) :
    (x.twist χ).twist η = x.twist (χ * η) := by
  rw [show x.twist χ = ofRep _ from rfl, twist_ofRep (x.irred.detTwist _) η]
  rw [SmRep.detTwist_detTwist, twist]

lemma twist_injective (χ : LocalChar K) :
    Function.Injective fun x : Irr K => x.twist χ := by
  intro x y e
  change x.twist χ = y.twist χ at e
  simpa [twist_twist] using congrArg (fun t => t.twist χ⁻¹) e

@[simp] lemma nu_zero : x.nu 0 = x := by simp [nu]

lemma nu_nu (s t : ℂ) : (x.nu s).nu t = x.nu (s + t) := by
  simp only [nu, twist_twist, LocalChar.normPow_add]

lemma nu_injective (s : ℂ) : Function.Injective fun x : Irr K => x.nu s :=
  twist_injective _

@[simp] lemma central_twist (χ : LocalChar K) :
    (x.twist χ).central = x.central * χ ^ x.rank :=
  (x.twist χ).central_eq ((x.hasCentral.detTwist χ).of_iso (x.rep_twist χ).symm)

@[simp] lemma central_nu (s : ℂ) :
    (x.nu s).central = x.central * LocalChar.normPow K s ^ x.rank :=
  x.central_twist _

lemma slope_twist (h : 0 < x.rank) (χ : LocalChar K) :
    (x.twist χ).slope = x.slope + χ.exponent := by
  have hpow (n : ℕ) : (χ ^ n).exponent = n * χ.exponent := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, ih, add_mul]
  apply mul_left_cancel₀ (show (x.twist χ).rank ≠ (0 : ℝ) by simpa using h.ne')
  rw [rank_mul_slope, central_twist, LocalChar.exponent_mul, hpow, rank_twist, mul_add,
    rank_mul_slope]

lemma slope_nu (h : 0 < x.rank) (s : ℂ) :
    (x.nu s).slope = x.slope + s.re := by
  rw [nu, slope_twist x h, LocalChar.exponent_normPow]

@[simp] lemma cuspidal_twist_iff (χ : LocalChar K) :
    Cuspidal (x.twist χ).rep ↔ Cuspidal x.rep :=
  (x.rep_twist χ).bz_cuspidal_iff.trans (cuspidal_detTwist_iff χ)

@[simp] lemma cuspidal_nu_iff (s : ℂ) :
    Cuspidal (x.nu s).rep ↔ Cuspidal x.rep :=
  x.cuspidal_twist_iff _

lemma unitary_twist (hu : x.rep.Unitarizable) {χ : LocalChar K} (hχ : χ.IsUnitary) :
    (x.twist χ).rep.Unitarizable :=
  (x.rep_twist χ).unitarizable_iff.mpr (hu.twist (fun _ => hχ _))

lemma conjugate_twist (χ η : LocalChar K)
    (h : ∀ a : Kˣ, (η a : ℂ) = conj (χ a : ℂ)) :
    (x.twist χ).conjugate = x.conjugate.twist η := by
  rw [twist, conjugate_ofRep (x.irred.detTwist _), conjugate,
    twist_ofRep x.irred.conjugate]
  exact congrArg ofRep (x.rep.conjugate_twist (detChar χ) (detChar η) fun _ => h _)

lemma conjugate_nu (s : ℂ) :
    (x.nu s).conjugate = x.conjugate.nu (conj s) := by
  apply conjugate_twist
  intro a
  rw [LocalChar.coe_normPow, LocalChar.coe_normPow, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal]

omit [LocalFld K] [IsUltrametricDist K] in
lemma dual_ofRep (hπ : π.Irred) : (ofRep π).dual = ofRep π.dual :=
  ofRep_congr (isIso_ofRep hπ).dual

variable [BasicTheory K]

lemma irred_dual : x.rep.dual.Irred :=
  x.irred.dual x.admissible

lemma rep_dual : x.dual.rep.IsIso x.rep.dual :=
  isIso_ofRep x.irred_dual

lemma repAt_dual (h : x.rank = n) :
    (x.dual.repAt h).IsIso (x.repAt h).dual := by
  subst n; exact rep_dual x

lemma dual_dual : x.dual.dual = x := by
  rw [show x.dual = ofRep _ from rfl, dual_ofRep x.irred_dual,
    ofRep_congr x.admissible.isIso_bidual.symm, ofRep_rep]

lemma dual_injective : Function.Injective (dual (K := K)) :=
  Function.Involutive.injective (fun x => dual_dual x)

lemma central_dual : x.dual.central = x.central⁻¹ :=
  x.dual.central_eq (x.hasCentral.dual.of_iso x.rep_dual.symm)

lemma slope_dual : x.dual.slope = -x.slope := by
  rw [slope, slope, central_dual, LocalChar.exponent_inv, neg_div, rank_dual]

lemma dual_twist (χ : LocalChar K) : (x.twist χ).dual = x.dual.twist χ⁻¹ := by
  rw [twist, dual_ofRep (x.irred.detTwist _), dual, twist_ofRep x.irred_dual]
  exact ofRep_congr (x.rep.twistDual (detChar χ)).isIso.symm

lemma dual_nu (s : ℂ) : (x.nu s).dual = x.dual.nu (-s) := by
  rw [nu, nu, dual_twist, LocalChar.normPow_neg]

lemma dual_conjugate : x.conjugate.dual = x.dual.conjugate := by
  rw [conjugate, dual_ofRep x.irred.conjugate, dual, conjugate_ofRep x.irred_dual]
  exact ofRep_congr x.rep.conjugateDual.isIso.symm

lemma hermDual_hermDual : x.hermDual.hermDual = x := by
  simp only [hermDual, dual_conjugate, dual_dual, conjugate_conjugate]

lemma hermDual_nu (s : ℂ) : (x.nu s).hermDual = x.hermDual.nu (-conj s) := by
  rw [hermDual, hermDual, dual_nu, conjugate_nu, map_neg]

lemma dual_eq_conjugate (hu : x.rep.Unitarizable) : x.dual = x.conjugate :=
  ofRep_congr (hu.conjugate_dual x.admissible).symm

lemma hermDual_eq (hu : x.rep.Unitarizable) : x.hermDual = x := by
  rw [hermDual, dual_eq_conjugate x hu, conjugate_conjugate]

end Irr

end OAI.NumberTheory.Langlands.BZ
