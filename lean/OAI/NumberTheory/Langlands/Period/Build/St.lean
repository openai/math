module

public import OAI.NumberTheory.Langlands.PeriodRealization
import OAI.NumberTheory.Langlands.Period.Build.Cris
import OAI.NumberTheory.Langlands.Period.Build.Kummer
import OAI.ArithmeticGeometry.Langlands.FF.GaloisLog
import OAI.NumberTheory.Langlands.PeriodAux.BanachQuotient
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Realizing the semistable ring and assembling the model

Compute the Kummer action on the formal logarithm by comparing with
analytic logarithms on the circle ring. Take the polynomial ring,
with this action, for the semistable period ring.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Build

open ArithmeticGeometry.Langlands

variable [FF.Theory] [FF.Theta] {p : ℕ} [Fact p.Prime]

local notation "k" => ℚ_[p]

private def κ (g : Gp p) : k := (Tilt.kummerP p g : k)

namespace DRPack

open RingTheory.Langlands

open FF Filter Topology

variable (D : DRPack p)

local notation "A" => Bt p (Cp p) Region.unit

private def z : D.plus := D.dvr.log (D.circle (BSt.ratio p))

omit [Theta] in
private def eps (a : ℤ_[p]) : A := B.teich p _ (Tilt.epsPow p a)

private theorem theta_eps (a : ℤ_[p]) : theta p _ (eps a) = 1 := by
  rw [eps, theta_teich, Tilt.sharp_epsPow]

private theorem theta_z : D.residue D.z = 0 :=
  D.dvr.residue_log (by rw [D.theta_circle, theta_ratio])

variable [TLaws]

private theorem log_eps (a : ℤ_[p]) :
    D.dvr.log (D.circle (eps a)) = (a : k) • D.plus_t := by
  let u := t p (Cp p) .unit
  let l : A := (a : k) • u
  have ht : Tendsto (logTrunc (eps a)) atTop (𝓝 l) := by
    have hs : Summable (pLogTerm (eps a)) :=
      B.summable_logTeich (near_one_of_sharp (by simp))
    have he : ∑' n, pLogTerm (eps a) n = l := logTeich_epsPow a
    rw [← he]
    exact hs.hasSum.tendsto_sum_nat
  have hx : u ∣ 1 - eps a := (theta_eq_zero_iff _).mp (by rw [map_sub, map_one, theta_eps, sub_self])
  have he : D.residue (D.circle (eps a)) = 1 := by rw [D.theta_circle, theta_eps]
  have hl : D.circle l = (a : k) • D.plus_t := by
    unfold l u
    rw [map_smul, D.circle_t]
  rw [← hl]
  apply D.dvr.sep_sub
  intro n
  have hd : u ^ n ∣ l - logTrunc (eps a) n := by
    apply Ideal.mem_span_singleton.mp
    refine (PeriodAux.closed_span _).mem_of_tendsto (ht.sub_const _) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact Ideal.mem_span_singleton.mpr
      ((pow_dvd_pow u n.le_succ).trans (logTrunc_approx hx hm))
  have hd' := map_dvd D.circle hd
  rw [map_pow, show D.circle u = _ from D.circle_t, map_sub, map_logTrunc k] at hd'
  simpa using dvd_sub (D.dvr.log_mod he n) hd'

private theorem smul_z (g : Gp p) :
    g • D.z = D.z + κ g • D.plus_t := by
  let a := Tilt.kummerP p g
  have hm : g • BSt.ratio p = eps a * BSt.ratio p := by
    have h : ¬ Region.unit.plus := id
    rw [BSt.ratio, eps, smul_comm g, B.smul_teich _ _ (fun h' => (h h').elim),
      Tilt.smul_pFlat, B.teich_mul _ _ (fun h' => (h h').elim) (fun h' => (h h').elim),
      mul_smul_comm]
  have hx : D.residue (D.circle (BSt.ratio p)) = 1 := by rw [D.theta_circle, theta_ratio]
  have ht : D.plus_t ∣ g • D.plus_t := by
    rw [D.smul_t, Algebra.smul_def]; exact dvd_mul_left ..
  refine (D.dvr.map_log D.dvr (MulSemiringAction.toAlgHom k D.plus g) ht hx).trans ?_
  change D.dvr.log (g • D.circle _) = _
  rw [D.smul_circle, hm, map_mul, D.dvr.log_mul (by rw [D.theta_circle, theta_eps]) hx,
    D.log_eps, add_comm]
  rfl

end DRPack

open Polynomial

namespace St

variable {D : DRPack p} (P : CrPack D)

local notation "S" => Polynomial P.C
local notation "χ" => cycloQ ℚ_[p] p

private theorem ext {R : Type} [CommRing R] [Algebra k R] (f g : S →ₐ[k] R)
    (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) : ∀ x, f x = g x :=
  DFunLike.congr_fun (algHom_ext' (AlgHom.ext hc) hx)

private def σ (g : Gp p) : S →ₐ[k] S :=
  aevalTower (CAlgHom.comp (MulSemiringAction.toAlgHom k P.C g))
    (X + κ g • C P.t)

private theorem σ_C (g : Gp p) (a) : σ P g (C a) = C (g • a) := (aevalTower_C ..)

private theorem σ_X (g : Gp p) : σ P g X = X + κ g • C P.t := (aevalTower_X ..)

private theorem σ_one : ∀ x, σ P 1 x = x := by
  apply ext P _ (AlgHom.id k S)
  · intro a
    rw [σ_C, one_smul]; rfl
  · rw [σ_X, κ, Tilt.kummerP_one, PadicInt.coe_zero, zero_smul, add_zero]
    rfl

private theorem σ_mul (g h : Gp p) : ∀ x, σ P (g*h) x = σ P g (σ P h x) := by
  have he : κ (g*h) = κ g + κ h * χ g := by
    rw [κ, Tilt.kummerP_mul, PadicInt.coe_add, PadicInt.coe_mul, mul_comm]
    rfl
  refine ext P _ ((σ P g).comp (σ P h)) ?_ ?_
  · intro a
    rw [AlgHom.comp_apply, σ_C, σ_C, σ_C, mul_smul]
  · have hc : C (χ g • P.t) = χ g • C P.t :=
      map_smul (CAlgHom : P.C →ₐ[k] S) _ _
    rw [AlgHom.comp_apply, σ_X, σ_X, map_add, σ_X, map_smul, σ_C, P.smul_t, hc, he,
      add_smul, mul_smul, add_assoc]

private def j : S →ₐ[k] D.dr :=
  aevalTower P.j (algebraMap _ _ D.z)

private theorem j_X : j P X = algebraMap _ _ D.z := aevalTower_X ..
private theorem j_C (a) : j P (C a) = P.j a := aevalTower_C ..

private theorem smul_j [FF.TLaws] (g : Gp p) : ∀ x, g • j P x = j P (σ P g x) := by
  refine ext P ((MulSemiringAction.toAlgHom k D.dr g).comp (j P)) ((j P).comp (σ P g)) ?_ ?_
  · intro a; change g • j P (C a) = j P (σ P g (C a))
    rw [σ_C, j_C, j_C, P.smul_j]
  · change g • j P X = j P (σ P g X)
    rw [σ_X, map_add, map_smul, j_X, j_C, D.smul_plus, D.smul_z, map_add, P.map_t]
    exact congrArg (_ + ·) (map_smul (IsScalarTower.toAlgHom k D.plus D.dr) _ _)

private def dil (e : P.C ≃ₐ[k] P.C) (c : k) : S →ₐ[k] S :=
  aevalTower (CAlgHom.comp e.toAlgHom) (c • X)

private theorem dil_comp (e f : P.C ≃ₐ[k] P.C) (c d : k)
    (he : ∀ x, e (f x) = x) (hc : d * c = 1) :
    (dil P e c).comp (dil P f d) = AlgHom.id k S := by
  have hC (w : P.C ≃ₐ[k] P.C) (a : k) (x) :
      dil P w a (C x) = C (w x) := aevalTower_C ..
  refine AlgHom.ext (ext P _ _ ?_ ?_)
  · intro a; rw [AlgHom.comp_apply, hC, hC, he]; rfl
  · rw [AlgHom.comp_apply, dil, dil, aevalTower_X, map_smul, aevalTower_X, ← mul_smul,
      hc, one_smul]
    rfl

private def phi : S ≃ₐ[k] S :=
  have hp : (p : k) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  AlgEquiv.ofAlgHom (dil P P.phi (p : k)) (dil P P.phi.symm (p : k)⁻¹)
    (dil_comp P _ _ _ _ P.phi.apply_symm_apply (inv_mul_cancel₀ hp))
    (dil_comp P _ _ _ _ P.phi.symm_apply_apply (mul_inv_cancel₀ hp))

private theorem phi_C (a) : phi P (C a) = C (P.phi a) := aevalTower_C ..

private theorem phi_X : phi P X = (p : S) * X := by
  have : phi P X = (p : k) • X := aevalTower_X ..
  rw [this, Algebra.smul_def, map_natCast]

private def N : S →ₗ[k] S := -(derivative.restrictScalars k)

private theorem N_mul (x y) : N P (x * y) = N P x * y + x * N P y := by
  change -derivative _ = -derivative x * y + x * -derivative y
  rw [derivative_mul, neg_add, neg_mul, mul_neg]

private theorem N_C (a) : N P (C a) = 0 := by
  change -derivative _ = _; rw [derivative_C, neg_zero]

private theorem N_X : N P X = -1 := by change -derivative _ = _; rw [derivative_X]

private def data : PeriodData p :=
  letI := action (σ P) (σ_one P) (σ_mul P)
  letI := action_comm (σ P) (σ_one P) (σ_mul P)
  letI := P.j.toRingHom.toAlgebra
  letI := (j P).toRingHom.toAlgebra
  letI := tower P.j
  letI := tower (j P)
  letI : IsScalarTower P.C S D.dr := IsScalarTower.of_algebraMap_eq fun a => (j_C P a).symm
  { D.toDRData with
    cris := P.C
    cris_t := P.t
    cris_phi := P.phi
    st := S
    st_phi := phi P
    st_z := X
    st_N := N P }

end St

private theorem assemble [FF.TLaws]
    (D : ∀ (p : ℕ) [Fact p.Prime], DRPack p)
    (P : ∀ (p : ℕ) [Fact p.Prime], CrPack (D p)) :
    ∃ (R : PeriodRings) (M : @PeriodRingModel R), Nonempty (@PeriodRealization R M _ _) := by
  let R : PeriodRings := ⟨fun q => St.data (P q)⟩
  have hev (q) [Fact q.Prime] : Function.Bijective (BSt.eval q) := by
    change Function.Bijective (aeval (R := (P q).C) (X : Polynomial (P q).C))
    rw [aeval_X_left]; exact Function.bijective_id
  let M : PeriodRingModel := {
    theta q _ := (D q).residue
    dvr q _ := (D q).dvr
    fraction q _ := (D q).fraction
    theta_bar {q} _ := (D q).theta_bar
    theta_smul {q} _ := (D q).theta_smul
    smul_bar {q} _ := (D q).smul_bar
    smul_plus {q} _ := (D q).smul_plus
    smul_t {q} _ := (D q).smul_t
    smul_cris {q} _ := St.σ_C (P q)
    smul_st {q} _ := St.smul_j (P q)
    smul_phi {q} _ := (P q).smul_phi
    phi_cris {q} _ := St.phi_C (P q)
    eval_bijective := hev
    N_mul {q} _ := St.N_mul (P q)
    N_cris {q} _ := St.N_C (P q)
    N_z q _ := St.N_X (P q)
    map_t q _ := (P q).map_t
    isUnit_t q _ := (P q).isUnit_t
    phi_t q _ := (P q).phi_t
    z_integral q _ := ⟨(D q).z, (D q).theta_z, (St.j_X (P q)).symm⟩
    smul_z {q} _ g := ⟨κ g, St.σ_X (P q) g⟩
    phi_z q _ := St.phi_X (P q)
  }
  exact ⟨R, M, ⟨{
    ofCircle q _ := (D q).circle
    ofPlus q _ := (P q).i
    ofCircle_t q _ := (D q).circle_t
    ofPlus_t _ _ := rfl
    theta_ofCircle {q} _ := (D q).theta_circle
    smul_ofCircle {q} _ := (D q).smul_circle
    smul_ofPlus {q} _ := (P q).smul_i
    phi_ofPlus {q} _ := (P q).phi_i
    map_ofPlus {q} _ := (P q).map
    clear {q} _ := (P q).clear
    map_z q _ := St.j_X (P q)
    kummer {q} _ := St.σ_X (P q)
  }⟩⟩

public theorem exists_model [FF.TLaws] :
    ∃ (R : PeriodRings) (M : @PeriodRingModel R), Nonempty (@PeriodRealization R M _ _) :=
  assemble (fun q => (DRPack.nonempty q).some) (fun _ => (CrPack.nonempty _).some)

end OAI.NumberTheory.Langlands.Period.Build
