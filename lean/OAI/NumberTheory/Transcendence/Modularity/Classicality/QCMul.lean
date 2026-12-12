module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.QC
import OAI.NumberTheory.Transcendence.Modularity.Classicality.Layer
import OAI.NumberTheory.Transcendence.Modularity.Classicality.Extension
import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeExtend
import OAI.NumberTheory.Transcendence.Modularity.Aut.GReduction
import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp
import OAI.NumberTheory.Transcendence.Exponential.ME.Ramanujan

/-!
# Multiplication on QC via restriction to K
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular Classicality GLAd GLQr Filter Derivative EisensteinSeries
open scoped MatrixGroups

namespace QC
namespace Restrict
variable {k j w : ℕ}

private abbrev R : (GLAd → ℍ → ℂ) →ₗ[ℂ] (K → ℍ → ℂ) :=
  LinearMap.funLeft _ _ Subtype.val

private def V (k : ℕ) : Submodule ℂ (K → ℍ → ℂ) :=
  if 2 ≤ k then (A k).map R else ⊥

variable {f h : K → ℍ → ℂ}

private structure Ok (k : ℕ) (f : K → ℍ → ℂ) : Prop where
  smooth : IsLocallyConstant f
  slash (x) (γ : SL(2, ℤ)) : f x ∣[(k:ℤ)] γ = f (adSl γ⁻¹ * x)
  regular (x) : Regular (f x)

private theorem Ok.global (hf : Ok k f) (hz : ∀ x, IsZeroAtImInfty (f x)) (x) :
    Global k (f x) where
  holo := (hf.regular _).holo
  cusp hc := (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr fun γ _ => hf.slash x γ ▸ hz _
  inv := by
    have s := hf.smooth.comp_continuous (continuous_id.mul (continuous_const (y := x)))
    have e : {y | f (y*x) = f x} ∈ nhds (1:K) :=
      (s {f x}).mem_nhds (show f (1*x) = _ by rw [one_mul])
    rw [nhds_subtype] at e
    obtain ⟨N,hN,e⟩ := (Kp_basis.comap _).mem_iff.mp e
    have : NeZero N := ⟨hN⟩
    refine ⟨N, inferInstance, fun γ hγ => ?_⟩
    rw [hf.slash]
    apply e
    rw [Set.mem_preimage, val_adSl]
    exact (ad_sl_mem_Kp N _).mpr (inv_mem hγ)

private theorem char (hk : 2 ≤ k) :
    f ∈ V k ↔ Ok k f ∧ ∀ x, IsZeroAtImInfty (f x) := by
  rw [V, ite_eq_left hk]
  constructor
  · rintro ⟨v,hv,rfl⟩
    let a : A.rep k := ⟨v,hv⟩
    have h := A.form a
    have g (x : K) := h.isGlobal x.val
    refine ⟨⟨h.smooth.comp_continuous continuous_subtype_val, fun x γ => by
      change a.val x.val ∣[_] γ = a.val _
      rw [A.val_sl, Subgroup.coe_mul, val_adSl],
      fun x => regular_global (g x)⟩, fun x => ?_⟩
    have t := (regular_global (g x)).tendsto
    rw [Q_zero_global (g x)] at t
    exact t
  · rintro ⟨hf,hz⟩
    have s (γ : SL(2, ℤ)) (x y : K) (e : y.val = ad (sl γ) * x.val) :
        f y = f x ∣[(k:ℤ)] γ⁻¹ := by
      rw [hf.slash, inv_inv]
      exact congrArg f (Subtype.ext (by rw [Subgroup.coe_mul, val_adSl, e]))
    obtain ⟨v,hv⟩ := A.extend f (hf.global hz) hf.smooth s
    exact ⟨_,v.property,funext hv⟩

private theorem low (hf : f ∈ V k) (hk : ¬2 ≤ k) : f = 0 := by
  simpa [V, hk] using hf

private theorem regular (hf : f ∈ V k) (x) : Regular (f x) := by
  by_cases hk : 2 ≤ k
  · exact ((char hk).mp hf).1.regular x
  · rw [low hf hk]
    exact .zero

private theorem okmul (hh : Ok j h) (hf : f ∈ V k) : h * f ∈ V (k+j) := by
  by_cases hk : 2 ≤ k
  · obtain ⟨hf,hz⟩ := (char hk).mp hf
    refine (char (by omega)).mpr ⟨⟨hh.smooth.mul hf.smooth, ?_,
      fun x => (hh.regular x).mul (hf.regular x)⟩, ?_⟩
    · intro x γ
      rw [Nat.add_comm, Nat.cast_add, Pi.mul_apply, mul_slash_SL2, hh.slash, hf.slash]
      rfl
    · intro x
      have t := (hh.regular x).tendsto.mul (hz x)
      rw [mul_zero] at t
      exact t
  · simp [low hf hk]

private def pi (t : Module.End ℂ (ℍ → ℂ)) : Module.End ℂ (K → ℍ → ℂ) :=
  LinearMap.piMap fun _ => t

private theorem pi_pow (t) (i : ℕ) (f) (x) : (pi t ^ i) f x = (t^i) (f x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl

private theorem serre (hf : f ∈ V k) : (fun x => serreDerivative k (f x)) ∈ V (k+2) := by
  by_cases hk : 2 ≤ k
  · obtain ⟨hf,hz⟩ := (char hk).mp hf
    refine (char (by omega)).mpr ⟨⟨hf.smooth.comp (serreDerivative k), ?_,
      fun x => (hf.regular x).serre _⟩, ?_⟩
    · intro x γ
      rw [Nat.cast_add, Nat.cast_ofNat, ← Int.cast_natCast (R := ℂ),
        serreDerivative_slash_equivariant (hf.regular x).holo, hf.slash]
    · intro x
      have t := (hf.regular x).derivative.tendsto
      rw [(hf.regular x).Q_D, Rat.cast_zero, zero_mul] at t
      have t := t.sub ((regular_E2.tendsto.mul (hz x)).const_smul ((k:ℂ)/12))
      rw [mul_zero, smul_zero, sub_zero] at t
      rw [serre_w]
      exact t
  · rw [low hf hk]
    have e : serreDerivative k 0 = 0 := by
      rw [serre_w, ← Regular.zero.diffOp_eq]
      simp
    simp_rw [Pi.zero_apply, e]
    exact (V _).zero_mem

private theorem triangle : Triangle V (pi timesE) (pi diffOp) := by
  refine .mk (fun x => LinearMap.proj x) (fun _ _ => funext)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => regular)
    (fun k f hf => ⟨_,serre hf,fun _ => rfl⟩) ?_
  have e : Ok 4 (fun _ => ⇑E₄) :=
    ⟨.const _, fun _ γ => Exponential.ME.Modular.modular_slash _ γ,
      fun _ => ⟨1,one_pos,_,by rw [Nat.cast_one]; exact Exponential.ME.Modular.sum_modular _⟩⟩
  exact fun k f hf => ⟨_,okmul e hf,fun _ => rfl⟩

private theorem theta_pi (m i : ℕ) (v : A.twisted m i) :
    R (theta m i v) = (pi diffOp ^ i) (R v.val) := by
  funext x
  rw [pi_pow]
  exact (theta_apply ..).trans (by rw [detNegPow_K _ x.property, one_smul]; rfl)

private theorem image (w) :
    (QC w).map R = layer V (pi timesE) w (w+1) := by
  rw [← triangle.eq (by simp [V])]
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, QC, Submodule.span_le]
    rintro _ ⟨m,i,e,v,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, theta_pi]
    exact mem_layer (by rw [V, ite_eq_left (by omega)]; exact ⟨_,v.property,rfl⟩) e (by omega)

  · apply layer_le
    intro k i _ e f hf
    by_cases hk : 2 ≤ k
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [V, ite_eq_left hk] at hf
      obtain ⟨v,hv,rfl⟩ := hf
      exact ⟨_, theta_mem e ⟨v,hv⟩, theta_pi _ i ⟨v,hv⟩⟩
    · simp [low hf hk]

private theorem mul_le (hh : Ok j h) :
    (QC w).map R ≤ ((QC (w+j)).map R).comap (LinearMap.mulLeft _ h) := by
  rw [image, image]
  apply layer_le
  intro k i hi e f hf
  have a : h * (pi timesE ^ i) f = (pi timesE ^ i) (h * f) := by
    funext x
    rw [Pi.mul_apply, pi_pow, pi_pow, timesE_pow, timesE_pow, Pi.mul_apply, mul_left_comm]
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply, a]
  exact mem_layer (okmul hh hf) (by omega) (by omega)

private theorem ok_multiplier {h} (hh : Multiplier j h) : Ok j (R h) where
  smooth := hh.smooth.comp_continuous continuous_subtype_val
  regular _ := hh.regular _
  slash x γ := by
    symm
    apply (sl_cov_iff ..).mp
    intro z
    have e := hh.slash (sl γ) (adSl γ⁻¹ * x).val z
    rw [real_sl, Subgroup.coe_mul, val_adSl, map_inv, map_inv, mul_inv_cancel_left] at e
    rw [← map_inv, ← map_inv, ← val_adSl] at e
    exact e

private theorem diff_affine (a : ℚ) (ha : 0 < a) (b : ℂ) (T : ℍ → ℍ)
    (e : ∀ z, (T z : ℂ) = a * (z:ℂ) + b) {f} (hf : Regular f) (i : ℕ) :
    ((diffOp^i) f ∘ T) = ((a:ℂ)⁻¹ ^ i) • (diffOp^i) (f ∘ T) := by
  refine ((hf.diffOp_pow i).affine _ ha b T e).ext
    (((hf.affine _ ha b T e).diffOp_pow i).smul _) (fun r => ?_)
  rw [(hf.diffOp_pow i).Q_affine a ha b T e, hf.Q_diffOp_pow, map_smul,
    (hf.affine _ ha b T e).Q_diffOp_pow, hf.Q_affine a ha b T e,
    Rat.cast_div, div_eq_mul_inv, mul_pow, smul_eq_mul]
  ring

private theorem upper {f : GLAd → ℍ → ℂ} (hf : f ∈ QC w) {γ : GLQr} (h : γ.val 1 0 = 0)
    (x : GLAd) (z : ℍ) :
    f (ad γ * x) (real γ • z) =
      (γ.val.det.val:ℂ)⁻¹ * (γ.val 1 1:ℂ)^w * f x z := by
  induction hf using QC.induction with
  | zero => simp
  | add _ _ _ _ p q => simp [p,q,mul_add]
  | smul _ _ _ p => simp [p, mul_left_comm]
  | theta m i hw v =>
    have e : v.val (ad γ * x) ∘ (real γ • ·) =
        ((γ.val.det.val:ℂ)⁻¹ * (γ.val 1 1:ℂ)^(m+2)) • v.val x :=
      funext fun z => ((A.form v).slash_at γ x z).trans (by rw [denom_upper h]; rfl)
    have d := congrFun (diff_affine _ (slope_pos h) _ _ (smul_upper h)
      (regular_global ((A.form v).isGlobal (ad γ*x))) i) z
    rw [Function.comp_apply, e, map_smul] at d
    rw [theta_apply, theta_apply, Pi.smul_apply, d, map_mul, detNegPow_apply _ (ad γ),
      detAbs_ad, Units.val_inv_eq_inv_val, Rat.cast_inv, inv_inv, ← hw]
    have p : γ.val.det.val * (γ.val 0 0 / γ.val 1 1)⁻¹ = (γ.val 1 1)^2 := by
      rw [mul_inv_eq_iff_eq_mul₀ (slope_pos h).ne', det_upper h]
      have := br_ne h
      field_simp
    rw [pow_add _ (m+2), pow_mul, ← Rat.cast_pow _ 2, ← p, Rat.cast_mul, Rat.cast_inv]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end Restrict

open Restrict

theorem mul_mem {w j f h} (hh : Multiplier j h) (hf : f ∈ QC w) :
    h * f ∈ QC (w+j) := by
  obtain ⟨g,hg,e⟩ := mul_le (w := w) (ok_multiplier hh)
    (show R f ∈ _ from ⟨_,hf,rfl⟩)
  suffices g = h*f by exact this ▸ hg
  funext x z
  obtain ⟨γ,b,y⟩ := exists_upper x
  have eq : g (ad γ*x) (real γ • z) = h (ad γ*x) (real γ • z) * f (ad γ*x) (real γ • z) :=
    congrFun (congrFun e ⟨_,y⟩) _
  rw [upper hg b, hh.slash, denom_upper b, upper hf b] at eq
  apply mul_left_cancel₀
    (mul_ne_zero (inv_ne_zero (Rat.cast_ne_zero.mpr γ.val.det.ne_zero))
      (pow_ne_zero (w+j) (Rat.cast_ne_zero.mpr (br_ne b))))
  rw [eq, Pi.mul_apply, Pi.mul_apply]
  ring

end QC
end OAI.NumberTheory.Transcendence.Modularity
