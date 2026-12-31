module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KChar
public import OAI.NumberTheory.Langlands.FRep.Average
public import OAI.NumberTheory.Langlands.FRep.FixedHom
public import OAI.NumberTheory.Langlands.WeilDegree.Degree
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.FRepClass
import OAI.NumberTheory.Langlands.URep.URepBasic

/-!
# Invariants and unramified lines
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel

open MeasureTheory.Langlands

open URep URep.Class

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {x y : Class G}

lemma kills_iff_rep (x : Class G) (N : Subgroup G) :
    Kills x N ↔ N ≤ x.rep.ρ.ker := by
  let e := Matrix.toLpLinAlgEquiv (n := Fin x.dim) (R := ℂ) 2
  have he (g : G) : g ∈ x.rep.ρ.ker ↔ x.char g = x.dim := by
    change e (x.ρ g) = 1 ↔ _
    rw [← map_one e, e.injective.eq_iff]
    exact rho_one_iff ..
  exact ⟨fun h _ hg => (he _).mpr (h _ hg), fun h _ hg => (he _).mp (h hg)⟩

lemma kills_iff_fixedDim (x : Class G) (N : Subgroup G) :
    Kills x N ↔ x.rep.fixedDim N = x.dim := by
  rw [kills_iff_rep, ← FRep.fixedDim_eq_dim, x.urep.dim_rep]

lemma mult_one (x : Class G) (N : Subgroup G) :
    (1 : Class N).homDim (x.comp (inc N)) = x.rep.fixedDim N := by
  rw [← homDim_toClass, toClass_one, toClass_comp, FRep.fixedDim_eq_homDim,
    ← FRep.Class.homDim_cl, FRep.cl_one, FRep.cl_comp, rep_cl]
  rfl

lemma kills_of_pos (N : Subgroup G) [N.Normal] (hx : x.Simple)
    (hp : 0 < x.rep.fixedDim N) : Kills x N := by
  have h : x.rep.fixedSubmodule N ≠ ⊥ := by
    intro e
    rw [FRep.fixedDim, e, finrank_bot] at hp
    omega
  rw [kills_iff_rep, ← FRep.fixedSubmodule_eq_top]
  rcases hx.eq_bot_or_top (x.rep.fixedSubrep N) with hb | ht
  · exact (h (congrArg (fun s : x.rep.Subrep => s.toSubmodule) hb)).elim
  · exact congrArg (fun s : x.rep.Subrep => s.toSubmodule) ht

lemma kills_of_one (N : Subgroup G) [N.Normal] (hx : x.Simple)
    (hp : Part 1 (x.comp (inc N))) : Kills x N := by
  rw [part_iff simple_one, mult_one] at hp
  exact kills_of_pos N hx hp

open _root_.MeasureTheory

lemma fixed_integral [IsTopologicalGroup G] (x : Class G) (N : Subgroup G)
    [CompactSpace N] [MeasurableSpace N] [BorelSpace N] :
    (x.rep.fixedDim N : ℂ) = ∫ g : N, x.char g ∂haarProb N := by
  rw [FRep.fixedDim_eq_integral _ _ x.urep.isContinuous_rep, x.urep.char_rep]

lemma kills_small [IsTopologicalGroup G] (N : Subgroup G) [CompactSpace N]
    (h : ∀ g ∈ N, ‖x.dim - x.char g‖ ≤ 1/2) : Kills x N := by
  borelize ↥N
  have hb : ‖(x.dim : ℂ) - x.rep.fixedDim N‖ ≤ 1/2 := by
    let f (g : N) := x.char g
    have hf : Continuous f := x.continuous_char.comp continuous_subtype_val
    have hs : Integrable f (haarProb N) := hf.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have eq : (x.dim : ℂ) - x.rep.fixedDim N = ∫ g : N, x.dim - f g ∂haarProb N := by
      rw [fixed_integral, integral_sub (integrable_const _) hs, integral_const]
      simp [f]
    rw [eq]
    simpa using norm_integral_le_of_norm_le_const (μ := haarProb N)
      (f := fun g => x.dim - f g) (Filter.Eventually.of_forall fun g => h g g.2)
  have hd : x.rep.fixedDim N ≤ x.dim := (FRep.fixedDim_le ..).trans x.urep.dim_rep.le
  rw [← Nat.cast_sub hd, Complex.norm_natCast] at hb
  have hh : x.dim - x.rep.fixedDim N < 1 := by
    exact_mod_cast lt_of_le_of_lt hb (show (1:ℝ)/2 < 1 by norm_num)
  rw [kills_iff_fixedDim]
  omega

open WeilDegree

lemma dim_of_unram [WeilDegree G] (hx : x.Simple) (hk : Kills x (inertia G)) : x.dim = 1 := by
  have hs : (x.comp (.id G)).Simple := by rwa [comp_id]
  have he : ad x = (ad x).dim • 1 := by
    apply char_injective
    funext g
    have comm (h : G) : x.ρ g * x.ρ h = x.ρ h * x.ρ g := by
      have hw : g*h/(h*g) ∈ inertia G := by simp [add_comm]
      have ht : x.ρ (g*h/(h*g)) = 1 := (rho_one_iff ..).mpr (hk _ hw)
      rw [← map_mul, ← map_mul, ← div_mul_cancel (g*h) (h*g), map_mul, ht, one_mul]
    obtain ⟨c,hc⟩ := scalar_of_commute hs comm
    rw [ad_of_scalar hc]
    change _ = charHom G _ _
    rw [map_nsmul, map_one]
    simp
  have hn (n : ℕ) : (1 : Class G).homDim (n • 1) = n := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, homDim_add_right, end_simple simple_one, ih]
  have e := end_simple hx
  rw [← ad_one, he, hn, ad, dim_mul, dim_dual] at e
  exact (mul_eq_one.mp e).1

lemma line_rules (hd : x.dim = 1) :
    (∀ g h, x.char (g*h) = x.char g * x.char h) ∧ (∀ g, ‖x.char g‖ = 1) := by
  have hm : ∀ g h, x.char (g*h) = x.char g * x.char h := by
    have ht {n : ℕ} (dn : n=1) (a b : Matrix (Fin n) (Fin n) ℂ) :
        (a*b).trace = a.trace * b.trace := by
      subst n; simp [Matrix.trace, Matrix.mul_apply]
    intro g h
    change (x.ρ (g*h)).trace = _
    rw [map_mul, ht hd]; rfl
  refine ⟨hm, fun g => ?_⟩
  have e := congrArg norm (hm g⁻¹ g)
  rw [inv_mul_cancel, char_one_group, hd, Nat.cast_one, norm_one, norm_mul, Class.char_inv,
    RCLike.norm_conj] at e
  nlinarith [norm_nonneg (x.char g)]

def lineHom (hd : x.dim = 1) : G →ₜ* ℂ where
  toFun := x.char
  map_one' := by rw [char_one_group, hd, Nat.cast_one]
  map_mul' := (line_rules hd).1
  continuous_toFun := x.continuous_char

lemma unram_eq [WeilDegree G] (hd : x.dim = 1) (hk : Kills x (inertia G)) (g : G) :
    x.char g = x.char (frob G) ^ deg g := by
  let f := lineHom hd
  change f g = f (frob G) ^ deg g
  let t := frob G ^ deg g
  have hw : g / t ∈ inertia G := by simp [t]
  have e : f (g/t) = 1 := (hk _ hw).trans (by simp [hd])
  calc f g = f ((g/t)*t) := by rw [div_mul_cancel]
       _ = _ := by rw [map_mul, e, one_mul]; exact map_zpow f ..

lemma no_self (N : Subgroup G) (hx : x.Simple) (hN : (x.comp (inc N)).Simple)
    (hy : y.dim = 1) (hk : Kills y N) (he : y * x = x) : y = 1 := by
  obtain ⟨t, ht⟩ := one_ad hx
  have e := end_simple hN
  rw [← ad_one, ← ad_comp, ht, comp_add, comp_one, homDim_add_right, end_simple simple_one] at e
  classical
  have hp := (self_iff hx hy).mp he
  rw [part_iff (simple_of_dim_one hy), ht, homDim_add_right,
    homDim_eq_of_simple _ _ (simple_of_dim_one hy) simple_one] at hp
  by_contra h
  rw [ite_eq_right h, zero_add] at hp
  have hq := ((part_iff (simple_of_dim_one hy)).mpr hp).comp (inc N)
  rw [(kills_iff y N).mp hk, hy, one_smul, part_iff simple_one] at hq
  omega

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel
