module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Thread

import OAI.NumberTheory.RankCircuits.XL.Seed.Scouts
import OAI.NumberTheory.RankCircuits.XL.Seed.Nest

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open UpperHalfPlane hiding I
open OAI.NumberTheory.Transcendence.MixedTate.Modular ModularForm SlashAction
open scoped MatrixGroups ComplexConjugate

/-! Completing the converse. -/
open North Gal Filter Matrix CongruenceSubgroup

namespace Frond
variable {r : GRes trio} (w : Frond r)

private def stride : ℕ := 3 * w.C.den
private lemma lvl_step : (w.lvl:ℚ) = w.C * w.stride := by rw [w.lvl_rat]; simp [stride]

private lemma eventual_nz (n : ℕ) (h : 0 < n) :
    ∀ᶠ p : Nat.Primes in cofinite, (n : ZMod p) ≠ 0 :=
  (prime_gt n).mono (fun _ hp eq ↦ hp.not_ge (Nat.le_of_dvd h
    ((ZMod.natCast_eq_zero_iff ..).mp eq)))

private lemma stride_nz : ∀ᶠ p : Nat.Primes in cofinite, (w.stride : ZMod p) ≠ 0 :=
  eventual_nz _ (Nat.mul_pos (by decide) w.C.den_pos)

private lemma sums (s : Shunt w.E w.C w.ε) :
    ∀ᶠ p : Nat.Primes in cofinite, w.E.SumSpace p w.C w.ε (ω p) := by
  filter_upwards [w.solo,show ∀ᶠ p in cofinite, p ≠ trio by simp] with p song ne u v
  refine w.E.space_sum w.mirror.pos s ?_ song.2 song.1 u v
  have nz : (p : ZMod trio) ≠ 0 := fun e ↦ ne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq
    trio.prop p.prop).mp ((ZMod.natCast_eq_zero_iff ..).mp e)).symm)
  rw [ω_apply,map_intCast]
  exact (sq _).symm.trans (ω_sq nz)

private lemma split [Might] (s : Shunt w.E w.C w.ε) :
    ∀ᶠ p in cofinite, clearDay r p → w.Law p := by
  filter_upwards [w.sums s,w.twirls,w.stride_nz,eventual_nz _ w.lvl_pos,
    show ∀ᶠ p in cofinite, p ≠ trio by simp] with p sums tw m d ne day γ h bot
  obtain ⟨j,left⟩ := gamma0_dvd h
  let y : ℤ := w.stride * j
  have gap := w.E.space_formula (o := ω p) w.mirror.pos s γ y bot
    (by rw [left]; unfold y; push_cast; rw [w.lvl_step,mul_assoc])
  apply sub_eq_zero.mp
  apply (slash_eq_zero_iff (1:ℤ) (pivot w.C 1) _).mp
  apply (slash_eq_zero_iff (1:ℤ) (Umat (y/(p:ℚ))) _).mp
  rw [← gap]
  rw [omega_day ne day] at sums ⊢
  apply w.E.space_split w.mirror.pos sums
  · intro χ hn
    have mirror := tw day χ hn
    rw [zpow_one,zpow_one] at mirror
    exact mirror.shunt w.tiara (organic_scarf χ w.organic) (w.plays_scarf χ)
  · have det := γ.prop
    rw [det_fin_two,bot,left] at det
    apply_fun (Int.cast (R := ZMod p)) at det
    push_cast at det
    unfold y
    rw [Int.cast_mul,Int.cast_natCast,← mul_assoc (lacquer p w.C),
      ← lacquer_nat m,← map_mul,← w.lvl_step,lacquer_nat d]
    rw [ZMod.natCast_self] at det
    linear_combination -det

private def gap (p : Nat.Primes) (γ : SL(2,ℤ)) :=
  (w.E.spray ∣[(1:ℤ)] γ - ω p • w.E.spray) ∣[(1:ℤ)] pivot w.C 1

variable {p : Nat.Primes}

private lemma pinhole (s : Shunt w.E w.C w.ε) (com : w.Common p)
    (γ : SL(2,ℤ)) (h : γ ∈ Gamma0 w.lvl) (bot : γ 1 1 = p)
    (x : ZMod p) (j : ℤ) (rel : x * (w.lvl * j) = -1) :
    w.gap p γ ∣[(1:ℤ)] Umat (j * w.stride / (p:ℚ)) =
      w.E.space w.C w.ε (ω p) x (w.stride * j) := by
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨a,ea⟩ : (p:ℤ) ∣ 1 + x * (w.lvl * j) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [rel,add_neg_cancel]
  let δ : SL(2,ℤ) := ⟨!![a,x; w.lvl*j,p], by
    rw [det_fin_two_of]
    linear_combination -ea⟩
  have mem : δ ∈ Gamma0 w.lvl := by
    apply Gamma0_mem.mpr
    change (((w.lvl : ℤ) * j : ℤ) : ZMod w.lvl) = 0
    push_cast
    simp
  have left : (δ 1 0 : ℚ) = w.C * ((w.stride*j : ℤ):ℚ) := by
    change ((w.lvl*j : ℤ):ℚ) = _
    push_cast; rw [w.lvl_step,mul_assoc]
  rw [gap,com γ h bot δ mem rfl,mul_comm (j:ℚ)]
  have eq := w.E.space_formula (o := ω p) w.mirror.pos s δ _ rfl left
  push_cast at eq
  exact eq.symm

private lemma law (s : Shunt w.E w.C w.ε) (com : w.Common p)
    (m : (w.stride : ZMod p) ≠ 0) (d : (w.lvl : ZMod p) ≠ 0)
    (sums : w.E.SumSpace p w.C w.ε (ω p)) : w.Law p := by
  let u : Equiv.Perm (ZMod p)ˣ :=
    (Equiv.mulLeft (-(Units.mk0 _ d))).trans (Equiv.inv _)
  let v : Equiv.Perm (ZMod p)ˣ := Equiv.mulLeft (Units.mk0 _ m)
  intro γ h bot
  have gapFix (i : (ZMod p)ˣ) (j : ℤ) (hj : (j:ZMod p) = i.val) :
      w.gap p γ ∣[(1:ℤ)] Umat (j * w.stride / (p:ℚ)) =
        w.E.space w.C w.ε (ω p) (u i).val (v i).val := by
    rw [w.pinhole s com γ h bot (u i).val j,hj]
    · rfl
    · rw [hj]
      change (((-(Units.mk0 _ d)) * i)⁻¹).val * _ = _
      rw [neg_mul,inv_neg,Units.val_neg,neg_mul]
      congr 1
      change ((_ * i)⁻¹).val * (Units.mk0 _ d * i).val = _
      rw [← Units.val_mul,inv_mul_cancel]
      rfl
  apply sub_eq_zero.mp
  apply (slash_eq_zero_iff (1:ℤ) (pivot w.C 1) _).mp
  change w.gap p γ = 0
  apply vanish_step (p := p) _ w.stride
  · intro k
    apply sub_eq_zero.mp
    apply (slash_eq_zero_iff (1:ℤ) (Umat ((1:ℤ) * w.stride / (p:ℚ))) _).mp
    rw [slash_sub,← slash_mul,← U_add,
      show k * w.stride + (1:ℤ) * w.stride / (p:ℚ) =
          (↑(k*p+1:ℤ)) * w.stride / (p:ℚ) by
        have : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
        push_cast; field_simp,
      gapFix 1 _ (by simp),gapFix 1 _ (by simp),sub_self]
  · rw [← sums u v]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have e := gapFix i i.val.val (by simp)
      rwa [Int.cast_natCast] at e

open Topology

private lemma often_ur (r : GRes trio) : ∀ᶠ p in cofinite, r.Ur p := by
  have near : {x | r.rho x = 1} ∈ 𝓝 (1:GQ) :=
    r.continuous.continuousAt.eventually (show ∀ᶠ y in 𝓝 (r.rho 1), y = 1 from
      (isOpen_discrete _).mem_nhds (map_one r.rho))
  exact (eventual_inertia _ near).mono (fun p h g hg ↦ by
    change r.rho (loc p g) = _; simpa using h g hg 1)

theorem realizes [Might] [Chebot] : w.Realized := by
  have s := w.mirror.shunt w.tiara w.organic w.plays_none
  have doff : Doffs w.E.spray w.lvl := by
    apply w.doffs
    filter_upwards [w.sums s,w.stride_nz,eventual_nz _ w.lvl_pos,often_ur r]
      with p sums m d ur
    exact w.law s (w.common (w.split s) ur) m d sums
  have : NeZero w.lvl := ⟨w.lvl_pos.ne'⟩
  have inv (γ : SL(2,ℤ)) (h : γ ∈ Gamma1 w.lvl) :
      w.E.spray ∣[(1:ℤ)] γ = w.E.spray := by
    have g := gamma1_le w.lvl_dvd h
    rw [Gamma1_mem] at g
    rw [doff γ (by rw [Gamma0_mem]; rw [Gamma1_mem] at h; tauto),g.2.1,map_one,one_smul]
  obtain ⟨f,e,a⟩ := w.E.send w.lvl inv
  exact ⟨f,e.symm ▸ doff,a⟩
