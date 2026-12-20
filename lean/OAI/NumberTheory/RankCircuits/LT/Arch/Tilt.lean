module

public import OAI.NumberTheory.RankCircuits.LT.Arch.MeasureRest
public import OAI.NumberTheory.RankCircuits.LT.Arch.Slope

/-!
# Tilted translations of global functions; arch and finite beat formulas

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Chimes

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

open Amp

def logSize (x : (Ade K)ˣ) := Real.log (Ade.mass x)

lemma logSize_zpow (x : (Ade K)ˣ) (n : ℤ) : logSize (x^n) = n * logSize x := by
  let f : (Ade K)ˣ →* ℝ := ⟨⟨Ade.mass,Ade.mass_one⟩,Ade.mass_mul⟩
  have pow : Ade.mass (x^n) = (Ade.mass x)^n := by
    cases n with
    | ofNat n => exact map_pow f x n
    | negSucc n =>
      rw [zpow_negSucc,Ade.mass_inv,zpow_negSucc]
      exact congrArg _ (map_pow f x _)
  rw [logSize,pow, Real.log_zpow]; rfl

def tilt (x : (Ade K)ˣ) (f : GL2 (Ade K) → ℂ) : GL2 (Ade K) → ℂ :=
  fun g => fee (logSize x) * f (diagA x * g)

lemma tilt_one (f : GL2 (Ade K) → ℂ) : tilt 1 f = f :=
  funext fun g => by simp [tilt,logSize,fee_zero]

lemma tilt_mul (x y : (Ade K)ˣ) (f : GL2 (Ade K) → ℂ) :
    tilt (x*y) f = tilt x (tilt y f) :=
  funext fun g => by
    rw [tilt,tilt,tilt,logSize,Ade.mass_mul,
      Real.log_mul (Ade.mass_pos _).ne' (Ade.mass_pos _).ne',
      fee_add,mul_comm x y,map_mul,mul_assoc,mul_assoc]
    rfl

@[fun_prop] lemma continuous_tilt {f : GL2 (Ade K) → ℂ} (hf : Continuous f)
    (x : (Ade K)ˣ) : Continuous (tilt x f) := by unfold tilt; fun_prop

lemma tilt_add (x : (Ade K)ˣ) (f h : GL2 (Ade K) → ℂ) :
    tilt x (f+h) = tilt x f + tilt x h :=
  funext fun _ => mul_add ..

lemma tilt_smul (x : (Ade K)ˣ) (c : ℂ) (f : GL2 (Ade K) → ℂ) :
    tilt x (c • f) = c • tilt x f :=
  funext fun _ => mul_left_comm ..

variable {f : GL2 (Ade K) → ℂ} {S : Set Nat.Primes} {w : Windows K}

lemma tilt_act (x : (Ade K)ˣ) (A : Amp (GL2 (Ade K))) (hf : Continuous f) :
    A.act (tilt x f) = tilt x (A.act f) := by
  funext g
  simp only [tilt,act,mul_assoc]
  exact eval_left _ _ (by fun_prop)

lemma Level.tilt_eq (L : Level S w f) {x y : (Ade K)ˣ}
    (e : x / y ∈ rest S w) : tilt x f = tilt y f := by
  have h : tilt (x/y) f = f := funext fun g => by
    rw [tilt,logSize,e.1,Real.log_one,fee_zero,one_mul,e.2 f L]
  calc
    _ = tilt (y*(x/y)) f := by rw [mul_div_cancel _ _]
    _ = _ := by rw [tilt_mul,h]

lemma fee_inv (x : (Ade K)ˣ) : fee (logSize x⁻¹) = (fee (logSize x))⁻¹ := by
  simp [fee,logSize,neg_div,Real.exp_neg]

lemma fee_P (v : Spot K (some p)) : fee (logSize v.P) = v.rootQ := by
  have m : Ade.mass v.P = (v.size : ℝ)⁻¹ := by
    rw [Spot.P, Ade.mass_spot]
    simp [Spot.mass, v.norm_p, Spot.size]
  have pos := Ade.mass_pos v.P
  rw [m, inv_pos] at pos
  rw [fee,logSize,m,Real.log_inv,neg_div,neg_neg,Spot.rootQ,Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos pos, div_eq_mul_one_div]

lemma beat_act (L : Level S w f) {v : Spot K (some p)}
    (good : Good K p) (cent : ∀ g, f (scalar v.P * g) = f g)
    (ball : ∀ k ∈ v.ballG, ∀ g, f (g * v.place.postG k) = f g)
    {x : (Ade K)ˣ} (h : x * v.P ∈ rest S w) :
    (beat v).act f = tilt x f + tilt x⁻¹ f := by
  have cf := L.continuous
  have z : v.Z.act f = f := funext fun g => by
    rw [Spot.Z, point_act _ cf, ← (scalar_commute ..).eq, cent]
  have t : (star v.T).act f = v.T.act f := by
    calc
      _ = (star v.T * v.Z).act f := by rw [mul_act _ _ cf, z]
      _ = _ := by rw [← (v.Z_commute _).eq, v.Z_mul_star_T]
  have k := (v.eK_act_fixed cf).mpr (fun g a ha => ball a ha g)
  have d : diagD v.P = scalar v.P * diagA v.P⁻¹ := by
    rw [map_inv, (scalar_commute ..).eq, ← diagA_mul_diagD, inv_mul_cancel_left]
  rw [L.tilt_eq (x:=x) (y:=v.P⁻¹) (by rwa [div_inv_eq_mul]),
      ← L.tilt_eq (x:=v.P) (y:=x⁻¹) (by rwa [div_inv_eq_mul,mul_comm]),
      beat, smul_act, add_act, t]
  funext g
  rw [Pi.smul_apply, Pi.add_apply,v.T_act_upper L.up good cf k,
    d,mul_assoc (scalar _),cent,Pi.add_apply,tilt,tilt,fee_inv,fee_P,smul_eq_mul]
  ring

lemma side_loc {v : Spot K none} {x : v.Fˣ} (sq : IsSquare x)
    {h' h : Knob} (sh : Shifted h' h (logSize (v.place.postU x))) :
    Side (h'.loc v) (h.loc v) (logSize (v.place.postU x)) x := by
  let s := logSize (v.place.postU x)
  have log : v.deg * Real.log ‖(x:v.F)‖ = s := by
    rw [← Real.log_pow]; unfold s
    rw [logSize, Ade.mass_spot, Spot.mass]
  rcases v.arch_cases with d|d
  · let y := Units.map (v.real d).toMonoidHom x
    have n : ‖(y:ℝ)‖ = ‖(x:v.F)‖ := by
      have e := (v.real_isometry d).dist_eq (x:v.F) 0
      rw [map_zero, dist_zero_right, dist_zero_right] at e
      exact e
    have sy : IsSquare (y:ℝ) := sq.map ((v.real d).toMonoidHom.comp (Units.coeHom _))
    have lo : Real.log ‖(y:ℝ)‖ = s := by rw [n]; simpa [d] using log
    have side := (sh.side_real sy lo).push (iso_symm (v.real_isometry d)).continuous
    rw [show Units.map (v.real d).symm.toMonoidHom y = x from
      Units.ext ((v.real d).symm_apply_apply _)] at side
    rw [h'.loc_real _ d,h.loc_real _ d]; exact side
  · let y := Units.map (v.cplx d).toMonoidHom x
    have n : ‖(y:ℂ)‖ = ‖(x:v.F)‖ := by
      have e := (v.cplx_isometry d).dist_eq (x:v.F) 0
      rw [map_zero, dist_zero_right, dist_zero_right] at e
      exact e
    have lo : 2 * Real.log ‖(y:ℂ)‖ = s := by rw [n]; simpa [d] using log
    have side := (sh.side_complex lo).push (iso_symm (v.cplx_isometry d)).continuous
    rw [show Units.map (v.cplx d).symm.toMonoidHom y = x from
      Units.ext ((v.cplx d).symm_apply_apply _)] at side
    rw [h'.loc_complex _ d,h.loc_complex _ d]; exact side

lemma side_ade (L : Level S w f) {v : Spot K none}
    (cent : ∀ z : v.Fˣ, IsSquare (z:v.F) → ∀ g, f (scalar (v.place.postU z) * g) = f g)
    {x : v.Fˣ} (sq : IsSquare x) {h' h : Knob} (sh : Shifted h' h (logSize (v.place.postU x))) :
    (h'.ade v).act f = (2:ℂ)⁻¹ • (tilt (v.place.postU x) ((h.ade v).act f) +
      tilt (v.place.postU x)⁻¹ ((h.ade v).act f)) := by
  have cf := L.continuous
  funext g
  let r := v.place.readG g
  let g' := (v.place.postG r)⁻¹ * g
  have rg : v.place.readG g' = 1 := by simp [g', r]
  have e : g = v.place.postG r * g' := (mul_inv_cancel_left ..).symm
  let F a := f (v.place.postG a * g')
  have act (h : Knob) (a : GL2 v.F) :
      (h.ade v).act f (v.place.postG a * g') = (h.loc v).act F a := by
    have rot b : g' * v.place.postG b = v.place.postG b * g' :=
      commute_post (by rw [rg,one_mul,mul_one])
    rw [Knob.ade,Amp.act,push_apply _ v.place.continuous_postG (by fun_prop)]
    simp only [F,Amp.act,map_mul,mul_assoc,rot]
  have up u a : F (upper u * a) = F a := by
    unfold F
    rw [map_mul,Place.postG_upper,mul_assoc,L.up]
  have ct (z : v.Fˣ) (hz : IsSquare (z:v.F)) a : F (scalar z * a) = F a := by
    unfold F
    rw [map_mul,Place.postG_scalar,mul_assoc,cent _ hz]
  have log : logSize (v.place.postU x)⁻¹ = - logSize (v.place.postU x) := by simp [logSize]
  rw [e,act,side_loc sq sh (by unfold F; fun_prop) up ct r,
    ← act,← act,map_mul,map_mul,mul_assoc,mul_assoc,Place.postG_diagA,Place.postG_diagA,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply,tilt,tilt,map_inv,log]
  ring

end Chimes
end Arch
end OAI.NumberTheory.RankCircuits.LT
