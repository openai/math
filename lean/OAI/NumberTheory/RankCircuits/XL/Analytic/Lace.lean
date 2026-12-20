module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Glimmer
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Content
import OAI.Algebra.Order.MultiplicationBounds

/-!
# Untwisted and twisted roots

Convenient class of holomorphic functions with cusp expansions, not
requiring modularity. It includes roots twisted by parabolic characters.
The main bridge here is between such analytic data and horizontal classes,
at level ≥ 3.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped Manifold OnePoint

def tilt (F : ℍ → ℂ) (γ : SG) : ℍ → ℂ :=
  fun τ => F ((sgQ γ)⁻¹ • τ)

lemma tilt_one (F : ℍ → ℂ) : tilt F 1 = F := by
  funext _; simp [tilt]

structure Lace (N : ℕ) (F : ℍ → ℂ) : Prop where
  holo : MDiff F
  tilts (γ : SG) : Expands N (tilt F γ)

variable {N n : ℕ} {F G : ℍ → ℂ}

lemma Lace.expands (h : Lace N F) : Expands N F :=
  tilt_one F ▸ h.tilts 1

lemma Lace.sub (h : Lace N F) (k : Lace N G) : Lace N (F-G) where
  holo := h.holo.sub k.holo
  tilts γ := (h.tilts γ).sub (k.tilts γ)

lemma Lace.smul (h : Lace N F) (c : ℂ) : Lace N (c • F) where
  holo := mdifferentiable_const.mul h.holo
  tilts γ := (h.tilts γ).smul c

lemma Lace.pow (h : Lace N F) (n : ℕ) : Lace N (F^n) where
  holo := h.holo.pow n
  tilts γ := (h.tilts γ).pow n

lemma Lace.rotate (h : Lace N F) (γ : SG) : Lace N (tilt F γ) where
  holo := h.holo.comp (mdiff_QG_smul _)
  tilts δ := by
    have e : tilt (tilt F γ) δ = tilt F (δ*γ) := by
      funext τ; simp [tilt,mul_smul]
    exact e.symm ▸ h.tilts _

variable [NeZero N]

lemma sg_mem {γ : SG} (h : γ ∈ Gamma N) : sgQ γ ∈ GammaQ N := by
  rw [GammaQ_eq]; exact ⟨γ,h,rfl⟩

lemma Lace.weak (h : Lace N F) (hf : ∀ g ∈ GammaQ N, ∀ τ, F (g • τ) = F τ) :
    Weak N 0 F where
  holo := h.holo
  fixed γ hγ := funext fun τ => by rw [slash_weight_zero,← sgQ_smul,hf _ (sg_mem hγ)]
  expansions γ := by
    have e : F ∣[(0:ℤ)] γ = tilt F γ⁻¹ := by
      funext τ
      rw [slash_weight_zero,tilt,map_inv,inv_inv,sgQ_smul]
    exact e.symm ▸ h.tilts _

def Rise (N : ℕ) : QG := sgQ (ModularGroup.T ^ (N : ℤ))

lemma rise_mem (N : ℕ) [NeZero N] : Rise N ∈ GammaQ N :=
  sg_mem (by simpa only [Int.natAbs_natCast] using ModularGroup_T_pow_mem_Gamma N N dvd_rfl)

lemma rise_fix (N : ℕ) : Rise N • (∞ : Auto.P) = ∞ := by
  rw [QG.smul_infty_eq]
  change ((ModularGroup.T ^ (N:ℤ)).val 1 0 : ℚ) = 0
  rw [ModularGroup.coe_T_zpow]; exact Int.cast_zero

omit [NeZero N] in
lemma period_of_rise (h : ∀ τ, F (Rise N • τ) = F τ) : Period N F := by
  -- Also see Mathlib, SlashInvariantFormClass.periodic_comp_ofComplex.
  intro z
  let w := z + ((N : ℝ) : ℂ)
  have e : w.im = z.im := by simp [w]
  change F (ofComplex w) = F (ofComplex z)
  rcases le_or_gt z.im 0 with hz | hz
  · rw [ofComplex_apply_of_im_nonpos hz, ofComplex_apply_of_im_nonpos (e.le.trans hz)]
  · rw [← h (ofComplex z), Rise,sgQ_smul,modular_T_zpow_smul]
    congr 1
    ext1
    rw [ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos (hz.trans_le e.ge)]
    simp [w,add_comm]

open Filter

lemma slow_of_pow (hn : n ≠ 0) (h : Slow (F^n)) : Slow F := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨C,hC⟩ := (Asymptotics.isBigO_one_iff ℝ).mp hk
  refine ⟨k,(Asymptotics.isBigO_one_iff ℝ).mpr ⟨max C 1,?_⟩⟩
  rw [eventually_map] at hC ⊢
  filter_upwards [hC] with τ ht
  simp only [Pi.mul_apply,Pi.pow_apply,norm_mul,norm_pow] at ht ⊢
  by_cases hz : 1 ≤ ‖F τ‖
  · exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hz hn) (by positivity)).trans
      (ht.trans (le_max_left ..))
  · exact le_trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (not_le.mp hz).le (by positivity)
      (pow_le_one₀ (norm_nonneg _) (q_mem 1 τ).2.le)) (le_max_right ..)

lemma lace_of_parabolic (hF : MDiff F)
    (hs : ∀ γ, Slow (tilt F γ))
    (hp : ∀ g ∈ GammaQ N, ∀ z : Auto.P, g • z = z → ∀ τ, F (g • τ) = F τ) :
    Lace N F where
  holo := hF
  tilts γ := by
    apply (hs γ).expands _ (hF.comp (mdiff_QG_smul _))
    apply period_of_rise
    intro τ
    have e := GammaQ.conj_sgQ γ⁻¹ (rise_mem N)
    rw [map_inv,inv_inv] at e
    simpa only [tilt,mul_smul,smul_inv_smul] using hp _ e ((sgQ γ)⁻¹ • (∞ : Auto.P))
      (by rw [mul_smul,smul_inv_smul,mul_smul,rise_fix]) ((sgQ γ)⁻¹ • τ)

variable {x : X}

lemma Lace.read (h : Lace N F) (hm : x ∈ full N) (hl : Light x)
    (he : F^n = face x) : Reads N x (expansion N F ^ n) := by
  rw [← (h.expands.has.pow n).eq,he]
  exact hl.read hm

variable [Weighted]

lemma Rooted.period (h : Rooted N n x F) : Period N F :=
  period_of_rise (h.parabolic (rise_mem N) (rise_fix N))

lemma Rooted.lace (h : Rooted N n x F) : Lace N F :=
  lace_of_parabolic h.holo (fun γ => slow_of_pow h.ne (h.rotate γ).weak.expands.slow)
    (fun _ hg _ he => h.parabolic hg he)

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular (ord ord_pow ord_eq_top)

lemma Lace.anchor_value (hN : 3 ≤ N) (hn : n ≠ 0) (h : Lace N F)
    (hm : x ∈ full N) (hl : Light x) (hx : x ≠ 0) (he : F^n = face x) (z) :
    ∃ y ∈ full N, anchor z x = anchor z (y^n) := by
  cases z with
  | none =>
      obtain ⟨t,mt,ht⟩ := far_uniformizer hN (HasRoots.top N)
      refine ⟨t ^ (expansion N F).order,zpow_mem (mem_fiber.mp mt).1 _,?_⟩
      rw [anchor,(h.read hm hl he).far_eq hx,map_pow,map_zpow₀,ht,HahnSeries.order_pow,
        nsmul_eq_mul,zpow_neg,mul_comm (n : ℤ),zpow_mul,zpow_natCast,inv_zpow,inv_pow]
  | some c =>
      rw [anchor]
      generalize (j_surj c).choose = τ
      obtain ⟨a,ha⟩ := (spot_place τ).nontriv
      obtain ⟨t,mt,ht⟩ := spot_uniformizer hN (HasRoots.top N) (by rw [based_top]; trivial) ha
      have m : ord τ F ≠ ⊤ := by
        rw [Ne,ord_eq_top h.holo]
        rintro rfl
        exact hl.face_ne hx (he.symm.trans (zero_pow hn))
      lift (ord τ F) to ℕ using m with i e
      refine ⟨t ^ i,pow_mem (mem_fiber.mp mt).1 _,?_⟩
      rw [map_pow,map_pow,ht,hl.spot_eq,← he,ord_pow h.holo,← e,nsmul_eq_mul,
        ← Nat.cast_mul,fade_coe,Nat.mul_comm,pow_mul]

lemma Lace.rooted (hN : 3 ≤ N) (hn : n ≠ 0) (h : Lace N F)
    (hm : x ∈ full N) (hl : Light x) (hx : x ≠ 0) (he : F^n = face x) :
    Rooted N n x F := by
  refine ⟨hn,⟨hm,hx,fun w hw => ?_⟩,hl,h.holo,he⟩
  obtain ⟨z,γ,e⟩ := agree_anchor N hw
  obtain ⟨y,my,ey⟩ := (h.rotate γ).anchor_value hN hn (sgAct_full hm γ)
    (hl.rat _) ((map_ne_zero _).mpr hx) (by rw [sgAct,hl.face_rat,← he]; rfl) z
  have mt := sgAct_full my γ⁻¹
  have eq : w x = w (sgAct γ⁻¹ y ^ n) := by
    rw [e.eq hm (pow_mem mt _),turn_apply,ey,turn_apply,map_pow (sgAct γ),
      ← sgAct_mul,mul_inv_cancel,sgAct_one]
  exact ⟨_,mt,by rw [map_div₀,← eq,div_self (w.pos hx).ne']⟩

lemma Lace.grow (hN : 3 ≤ N) (hn : n ≠ 0) (h : Lace N F)
    (hf : F ≠ 0) (inv : ∀ g ∈ GammaQ N, ∀ τ, F (g • τ)^n = F τ ^ n) :
    Rooted N n (shape (F^n)) F := by
  have hw := (h.pow n).weak inv
  have l := (works hw).light
  have e := (works hw).face_shape
  refine h.rooted hN hn (shape_full hw) l ?_ e.symm
  intro hz
  rw [hz,face_zero] at e
  exact hf (funext fun τ => eq_zero_of_pow_eq_zero (congrFun e.symm τ))

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
