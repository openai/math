module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Quad
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Moderate

/-!
# Rational affine substitutions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm
open scoped MatrixGroups Real Manifold Topology



local notation "qp" => Function.Periodic.qParam

lemma Shows.substitute {f : ℍ → ℂ} {s : PowerSeries ℂ} {h : ℝ}
    (hf : Shows h s f) (k : ℝ) (t : ℍ → ℍ) (a : ℂ) (m : ℕ) (hm : m ≠ 0)
    (e : ∀ z, qp h (t z) = a * qp k z ^ m) :
    Shows k (expand m hm (rescale a s)) (f ∘ t) := by
  intro z
  rw [← (show Function.Injective (fun i => m*i) from
    fun _ _ => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm)).hasSum_iff ?_]
  · refine (hf (t z)).congr_fun (fun i => ?_)
    rw [Function.comp_apply,coeff_expand_mul,coeff_rescale,e,mul_pow,pow_mul]
    ring
  · intro i hi
    rw [coeff_expand,ite_eq_right,zero_mul]
    exact fun ⟨j,e⟩ => hi ⟨j,e.symm⟩

def root (N : ℕ) : ℂ := Complex.exp (2*π*I/N)

structure Aff where
  m : ℕ
  t : ℕ
  a : ℕ
  hm : m ≠ 0
  ht : t ≠ 0

namespace Aff

variable (u : Aff)

def move (z : ℍ) : ℍ :=
  ⟨(u.m:ℂ)*z + u.a/u.t, by simpa using mul_pos (show 0 < (u.m:ℝ) by
    exact_mod_cast Nat.pos_of_ne_zero u.hm) z.im_pos⟩

lemma coe_move (z : ℍ) : (u.move z : ℂ) = u.m*z + u.a/u.t := rfl

lemma move_high (z : ℍ) : z.im ≤ (u.move z).im := by
  have one : (1:ℝ) ≤ u.m := by exact_mod_cast Nat.pos_of_ne_zero u.hm
  change _ ≤ (u.move z : ℂ).im
  simpa [coe_move] using le_mul_of_one_le_left z.im_pos.le one

def sub : PowerSeries ℂ →+* PowerSeries ℂ :=
  (expand u.m u.hm).toRingHom.comp (rescale (root u.t ^ u.a))

lemma shows {f : ℍ → ℂ} {s : PowerSeries ℂ} (hf : Shows 1 s f) :
    Shows 1 (u.sub s) (f ∘ u.move) := by
  refine hf.substitute 1 u.move (root u.t ^ u.a) u.m u.hm (fun z => ?_)
  unfold Function.Periodic.qParam root
  rw [coe_move, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  congr 1
  push_cast
  ring

def level := u.m * u.t^2

lemma pos : 0 < u.level := Nat.pos_of_ne_zero (mul_ne_zero u.hm (pow_ne_zero _ u.ht))

end Aff

lemma sl_action (γ : SL(2,ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / denom γ z := by
  rw [ModularGroup.sl_moeb,coe_smul_of_det_pos (by simp)]
  simp [num]

lemma sl_denom (γ : SL(2,ℤ)) (z : ℍ) :
    denom γ z = (γ 1 0 : ℂ)*z + (γ 1 1 : ℂ) := by simp [ModularGroup.denom_apply]

namespace Aff

variable (u : Aff)

open Matrix in
lemma conjugate {g : SL(2,ℤ)} (hg : g ∈ Γ(u.level)) :
    ∃ x : SL(2,ℤ), (u.m:ℂ)*(x 1 0) = (g 1 0 : ℂ) ∧
      (∀ z, denom x (u.move z) = denom g z) ∧ (∀ z : ℍ, x • u.move z = u.move (g • z)) := by
  obtain ⟨h,-,c,d⟩ := Gamma_mem.mp hg
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp c
  obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (g 1 1 - g 0 0) u.level).mp (by simp [d,h])
  unfold level at hk hr
  push_cast at hk hr
  rw [sub_eq_iff_eq_add] at hr
  let x : SL(2,ℤ) := ⟨!![g 0 0 + (u.a:ℤ)*u.t*k,
    (u.m:ℤ)*g 0 1 + (u.a:ℤ)*u.m*u.t*r - (u.a:ℤ)^2*k;
    (u.t:ℤ)^2*k, g 1 1 - (u.a:ℤ)*u.t*k], by
      refine Eq.trans ?_ g.property
      rw [det_fin_two,det_fin_two]
      simp [hk,hr]
      ring⟩
  have tn : (u.t:ℂ) ≠ 0 := by exact_mod_cast u.ht
  have de (z : ℍ) : denom x (u.move z) = denom g z := by
    rw [sl_denom,sl_denom]
    simp [x, hk, coe_move]
    field_simp
    ring
  refine ⟨x, by simp [x,hk,mul_assoc], de, fun z => ?_⟩
  apply UpperHalfPlane.ext
  rw [coe_move,sl_action,sl_action,de,coe_move,
    div_eq_iff (denom_ne_zero g z),add_mul,mul_assoc,div_mul_cancel₀ _ (denom_ne_zero g z)]
  simp [x,sl_denom,hk,hr]
  field_simp
  ring

lemma sub_hol {s : PowerSeries ℂ} {w : ℕ} (hs : s ∈ hol 1 w)
    (hm : ∃ f, Shows 1 s f ∧ Moderate f) : u.sub s ∈ hol u.level w := by
  obtain ⟨f,hf⟩ := hs
  obtain ⟨g,hg,mg⟩ := hm
  obtain rfl := hg.unique hf
  refine (mg.pre _ u.move_high).hol_of_slash (u.shows hf) u.pos (fun g h => ?_)
  obtain ⟨x,-,de,e⟩ := u.conjugate h
  have he : ⇑f ∣[(w:ℤ)] x = ⇑f :=
    SlashInvariantForm.slash_action_eqn f _ ⟨x,Gamma_mem.mpr ⟨Subsingleton.elim ..,
      Subsingleton.elim ..,Subsingleton.elim ..,Subsingleton.elim ..⟩,rfl⟩
  funext z
  simpa only [SL_slash_apply,Function.comp_apply,de,e] using congrFun he (u.move z)

open EisensteinSeries OAI.NumberTheory.Transcendence.Exponential.ME.Modular

lemma defect (hm : Moderate E2) : (u.m:ℂ) • u.sub e2 - e2 ∈ hol u.level 2 := by
  refine (((hm.pre _ u.move_high).smul _).sub hm).hol_of_slash
    (((u.shows shows_e2).smul _).sub shows_e2) u.pos (fun g h => ?_)
  obtain ⟨x,c,de,e⟩ := u.conjugate h
  funext z
  have p := E2_slash g z
  have q := E2_slash x (u.move z)
  rw [SL_slash_apply,← c] at p
  rw [SL_slash_apply,de,e] at q
  simp only [SL_slash_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
    Nat.cast_ofNat]
  linear_combination (u.m:ℂ) * q - p

lemma sub_qm (hm : Moderate E2) : u.sub e2 ∈ qm u.level 2 := by
  have mem := Submodule.add_mem _ (hol_le_qm (u.defect hm)) (e2_mem_qm _)
  have ne : (u.m:ℂ) ≠ 0 := by exact_mod_cast u.hm
  simpa [ne] using Submodule.smul_mem _ (u.m:ℂ)⁻¹ mem

def dil (m : ℕ) (hm : m ≠ 0) : Aff := ⟨m,1,0,hm,one_ne_zero⟩

def twist (t : ℕ) (ht : t ≠ 0) (a : ℕ) : Aff := ⟨1,t,a,one_ne_zero,ht⟩

lemma sub_dil (m : ℕ) (hm : m ≠ 0) (s) : (dil m hm).sub s = expand m hm s := by
  change expand _ hm (rescale (_^0) s) = _
  rw [pow_zero,rescale_one,RingHom.id_apply]

lemma sub_twist (t : ℕ) (ht : t ≠ 0) (a : ℕ) (s) :
    (twist t ht a).sub s = rescale (root t ^ a) s := by
  change expand _ one_ne_zero (rescale _ s) = _
  rw [expand_one]; rfl

end Aff
end OAI.NumberTheory.RankCircuits.XL.Quasi
