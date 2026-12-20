module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Parcel
public import OAI.NumberTheory.RankCircuits.XL.Seed.Frond

import OAI.NumberTheory.RankCircuits.XL.North.Current
import OAI.NumberTheory.RankCircuits.XL.North.CyclHat

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open UpperHalfPlane hiding I
open OAI.NumberTheory.Transcendence.MixedTate.Modular ModularForm SlashAction
open scoped MatrixGroups ComplexConjugate

/-! Reaching more matrices by split primes in progressions. -/
open North Gal Auto Filter Topology Matrix CongruenceSubgroup

namespace Frond
variable {r : GRes trio} (w : Frond r)

def Law (p : Nat.Primes) : Prop :=
  ∀ γ ∈ Gamma0 w.lvl, γ 1 1 = p → w.E.spray ∣[(1:ℤ)] γ = ω p • w.E.spray

def Common (p : Nat.Primes) : Prop :=
  ∀ γ ∈ Gamma0 w.lvl, γ 1 1 = p → ∀ δ ∈ Gamma0 w.lvl, δ 1 1 = p →
    w.E.spray ∣[(1:ℤ)] γ = w.E.spray ∣[(1:ℤ)] δ


private lemma residue_of {c : ℤ} [NeZero c.natAbs] (g : GQ) (d : ℤ)
    (h : ∀ p : Nat.Primes, (c : ℤ_[p]) ∣ d - cycl p g) :
    (UnitHat.res c.natAbs (cyclHat g) : ZMod c.natAbs) = d := by
  choose y hy using h
  have e : (d : ZHat) - UnitHat.val (cyclHat g) = c * y := by
    ext1 p
    simp [hy p,cyclHat_apply]
  rw [UnitHat.val_res,eq_comm,← sub_eq_zero,← map_intCast (ZHat.res c.natAbs),
    ← map_sub,e,map_mul,map_intCast,
    (ZMod.intCast_zmod_eq_zero_iff_dvd c c.natAbs).mpr (by simp),zero_mul]

private lemma residue_frob {c : ℤ} [NeZero c.natAbs]
    (p : Nat.Primes) (gt : c.natAbs < p) (t : GQ) :
    (UnitHat.res c.natAbs (cyclHat (t * loc p (frob p) * t⁻¹)) : ZMod c.natAbs) = p := by
  rw [map_mul cyclHat,map_mul cyclHat,map_inv,mul_comm (cyclHat t),mul_inv_cancel_right,← Int.cast_natCast]
  apply residue_of
  intro q
  rcases eq_or_ne q p with rfl|ne
  · suffices IsUnit (c : ℤ_[q]) from this.dvd
    rw [← residue_ne_iff,map_intCast,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro dvd
    exact gt.not_ge (Nat.le_of_dvd (NeZero.pos _) (by simpa using Int.natAbs_dvd_natAbs.mpr dvd))
  rw [cycl_frob ne,Int.cast_natCast,sub_self]
  exact dvd_zero _

private lemma select [Chebot] {c : ℤ} [NeZero c.natAbs] (d : ℤ) (g : GQ)
    (cg : (UnitHat.res c.natAbs (cyclHat g) : ZMod c.natAbs) = d)
    (often : ∀ᶠ p : Nat.Primes in cofinite, (r.rho g = 1 → clearDay r p) → w.Law p) :
    ∃ p : Nat.Primes, c ∣ (p:ℤ)-d ∧ w.Law p := by
  obtain ⟨N,b⟩ := ((mem_cofinite.mp often).image (fun p : Nat.Primes ↦ (p:ℕ))).bddAbove
  have near : ∀ᶠ u in 𝓝 g,
      UnitHat.res c.natAbs (cyclHat u) = UnitHat.res c.natAbs (cyclHat g) ∧ r.rho u = r.rho g :=
    (((UnitHat.continuous_res _).comp continuous_cyclHat).continuousAt.eventually
      (show ∀ᶠ y in 𝓝 _, y = _ from (isOpen_discrete _).mem_nhds rfl)).and
        (r.continuous.continuousAt.eventually (show ∀ᶠ y in 𝓝 _, y = _ from (isOpen_discrete _).mem_nhds rfl))
  obtain ⟨p,h,t,e,a⟩ := Chebot.often g _ near (max c.natAbs N)
  obtain ⟨hc,hN⟩ := max_lt_iff.mp h
  refine ⟨p,?_,?_⟩
  · have : (c.natAbs:ℤ) ∣ (p:ℤ)-d := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,
        ← residue_frob p hc t,e,cg,sub_self]
    simpa using this
  · have imp : (r.rho g = 1 → clearDay r p) → w.Law p := by
      by_contra bad; exact hN.not_ge (b ⟨p,bad,rfl⟩)
    apply imp
    intro one
    rw [clearDay,show loc p (frob p) = t⁻¹ * (t * loc p (frob p) * t⁻¹) * t by group,
      map_mul,map_mul,a,one,mul_one,← map_mul,inv_mul_cancel,map_one]

private lemma triangular {γ : SL(2,ℤ)} (h : γ 1 0 = 0) :
    w.E.spray ∣[(1:ℤ)] γ = ω (γ 1 1) • w.E.spray := by
  have d := γ.prop
  rw [det_fin_two,h,mul_zero,sub_zero] at d
  have u : IsUnit (γ 1 1) := IsUnit.of_mul_eq_one_right _ d
  rw [← slash_qsl]
  rcases Int.isUnit_iff.mp u with t|t
  · rw [t,mul_one] at d
    rw [t,Int.cast_one,map_one,one_smul,
      show qsl γ = Umat (γ 0 1) by
        apply Units.ext
        rw [val_U,val_qsl,d,h,t]; simp,w.E.period]
  · have nz : (-1:ℚ) ≠ 0 := by norm_num
    have a : γ 0 0 = -1 := by rw [t] at d; linarith
    rw [t,Int.cast_neg,Int.cast_one,ω_neg,
      show qsl γ = Umat ((-(γ 0 1)):ℤ) * Zmat (-1) by
        apply Units.ext
        rw [Units.val_mul,val_U,val_Z nz,val_qsl,a,h,t,mul_fin_two]
        simp,
      slash_mul,w.E.period,slash_Z nz]
    norm_num

private lemma zero3 {γ : SL(2,ℤ)} (h : γ ∈ Gamma0 w.lvl) :
    (γ 1 0 : ZMod trio) = 0 :=
  Gamma0_mem.mp (gamma0_le w.lvl_dvd h)

private lemma reach {γ : SL(2,ℤ)} (h : γ ∈ Gamma0 w.lvl)
    (select : ∀ [NeZero (γ 1 0).natAbs], ∃ p : Nat.Primes,
      γ 1 0 ∣ (p:ℤ) - γ 1 1 ∧ w.Law p) :
    w.E.spray ∣[(1:ℤ)] γ = ω (γ 1 1) • w.E.spray := by
  rcases eq_or_ne (γ 1 0) 0 with z|z
  · exact w.triangular z
  have : NeZero (γ 1 0).natAbs := ⟨(Int.natAbs_pos.mpr z).ne'⟩
  obtain ⟨p,⟨k,e⟩,law⟩ := select
  have pe := sub_eq_iff_eq_add.mp e
  have d : (p:ZMod trio) = γ 1 1 := by
    rw [← Int.cast_natCast,pe,Int.cast_add,Int.cast_mul,w.zero3 h,zero_mul,zero_add]
  have mem : γ * ModularGroup.T ^ k ∈ Gamma0 w.lvl :=
    (Gamma0 _).mul_mem h (by rw [Gamma0_mem,ModularGroup.coe_T_zpow]; simp)
  conv_lhs =>
    rw [show γ = (γ * ModularGroup.T ^ k) * ModularGroup.T ^ (-k) by
      rw [_root_.zpow_neg,mul_inv_cancel_right]]
  rw [slash_mul,law _ mem,SL_smul_slash,← slash_qsl,qsl_T_zpow,w.E.period,d]
  simp [ModularGroup.coe_T_zpow,mul_apply,Fin.sum_univ_two,pe]

private lemma unit_bottom (γ : SL(2,ℤ)) (n : ℕ) (h : (γ 1 0 : ZMod n) = 0) :
    IsUnit (γ 1 1 : ZMod n) := by
  have d := γ.prop
  rw [det_fin_two] at d
  have a := congrArg (Int.cast (R := ZMod n)) d
  push_cast at a
  rw [h,mul_zero,sub_zero] at a
  exact IsUnit.of_mul_eq_one_right _ a

lemma doffs [Chebot] (all : ∀ᶠ p in cofinite, w.Law p) : Doffs w.E.spray w.lvl := by
  intro γ h
  apply w.reach h
  intro nz
  obtain ⟨u,e⟩ := unit_bottom γ (γ 1 0).natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simp))
  obtain ⟨g,c⟩ := surjective_cyclHat_res u
  exact w.select _ g (by rw [show UnitHat.res _ (cyclHat g) = u from c,e])
    (all.mono (fun _ h _ ↦ h))

lemma common [Chebot]
    (all : ∀ᶠ q in cofinite, clearDay r q → w.Law q) {p} (ur : r.Ur p) :
    w.Common p := by
  intro γ hγ eγ δ hδ eδ
  let m := γ * δ⁻¹
  have det := δ.prop
  rw [det_fin_two,eδ] at det
  have c : m 1 0 = (γ 1 0 - δ 1 0) * p := by
    simp [m,mul_apply,Fin.sum_univ_two,SpecialLinearGroup.SL2_inv_expl,eδ,eγ]
    ring
  have d : m 1 1 = 1 + (γ 1 0 - δ 1 0) * (-δ 0 1) := by
    simp [m,mul_apply,Fin.sum_univ_two,SpecialLinearGroup.SL2_inv_expl,eγ]
    linear_combination det
  have d3 : (m 1 1 : ZMod trio) = 1 := by
    rw [d]
    simp [w.zero3 hγ,w.zero3 hδ]
  rw [show γ = m*δ from (inv_mul_cancel_right γ δ).symm,slash_mul,
    w.reach ((Gamma0 _).mul_mem hγ ((Gamma0 _).inv_mem hδ)),d3,map_one,one_smul]
  intro nz
  have u : IsUnit (m 1 1 : ℤ_[p]) := by
    rw [← residue_ne_iff,map_intCast]
    exact (unit_bottom m p (by rw [c]; simp)).ne_zero
  obtain ⟨g,hg,cy⟩ := cycl_onto_inertia p u.unit
  apply w.select _ (loc p g) _ (all.mono (fun q h k ↦ h (k (ur g hg))))
  apply residue_of
  intro q
  rcases eq_or_ne q p with rfl|ne
  · rw [cy,u.unit_spec,sub_self]
    exact dvd_zero _
  rw [cycl_unram ne hg,Units.val_one,d,c]
  push_cast
  rw [add_sub_cancel_left]
  exact mul_dvd_mul (dvd_refl _) (padic_isUnit_prime ne).dvd
