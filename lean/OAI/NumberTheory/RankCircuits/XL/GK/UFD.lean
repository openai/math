module

public import OAI.NumberTheory.RankCircuits.XL.GK.Cavity
public import OAI.NumberTheory.RankCircuits.XL.GK.Ink
public import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open PowerSeries UniqueFactorizationMonoid

section Split
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Not dividing constants. -/
def slanted (P : R⟦X⟧) : Prop := ∀ c : R, c ≠ 0 → ¬ P ∣ C c

private lemma vertical {P : R⟦X⟧} (hP : Prime P) (h : ¬ slanted P) :
    ∃ c : R, ¬ IsUnit (C c) ∧ C c ∣ P := by
  unfold slanted at h
  push Not at h
  obtain ⟨c,hc,hd⟩ := h
  induction c using (wellFounded_dvdNotUnit (α := R)).induction with
  | h c ih =>
    obtain ⟨s,hs⟩ := hd
    have e : c = constantCoeff P * constantCoeff s := by
      rw [← map_mul, ← hs, constantCoeff_C]
    rw [e,map_mul] at hs
    have hn : ¬IsUnit (constantCoeff P) := mt isUnit_iff_constantCoeff.mpr hP.not_isUnit
    rcases hP.dvd_or_dvd (dvd_of_mul_right_eq _ hs.symm) with hp|hp
    · obtain ⟨t,ht⟩ := hp
      have un : IsUnit t := by
        rw [isUnit_iff_constantCoeff]
        have ee := congrArg constantCoeff ht
        rw [constantCoeff_C,map_mul] at ee
        have : constantCoeff P ≠ 0 := left_ne_zero_of_mul (e ▸ hc)
        rw [show constantCoeff t = 1 from mul_left_cancel₀ this (by rw [← ee,mul_one])]
        exact isUnit_one
      obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp un
      exact ⟨_, by rw [isUnit_iff_constantCoeff, constantCoeff_C]; exact hn,
        u, by rw [ht,mul_assoc,hu,mul_one]⟩
    · have : constantCoeff s ≠ 0 := right_ne_zero_of_mul (e ▸ hc)
      exact ih _ ⟨this,_,hn,e.trans (mul_comm _ _)⟩ this hp

private lemma splitter {p : ℕ} (hp : p ≠ 0) {F : R⟦X⟧} (hne : F ≠ 0)
    (h : ∀ P, Prime P → slanted P → Cavity p P F) :
    ∃ c H A, constantCoeff A = 1 ∧ F = C c * H^p * A := by
  induction F using (wellFounded_dvdNotUnit (α := R⟦X⟧)).induction with
  | h F ih =>
    by_cases hu : IsUnit F
    · obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp (isUnit_iff_constantCoeff.mp hu)
      refine ⟨constantCoeff F, 1, C d * F, ?_, ?_⟩
      · rw [map_mul,constantCoeff_C,mul_comm,hd]
      · rw [one_pow, mul_one, ← mul_assoc, ← map_mul, hd, map_one, one_mul]
    obtain ⟨P,hi,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hne

    have hP := hi.prime
    by_cases hs : slanted P
    · obtain ⟨G,e⟩ := (h P hP hs).dvd_pow hP hd
      rw [mul_comm] at e
      have hg := left_ne_zero_of_mul (e ▸ hne)
      have hp' : ¬ IsUnit (P^p) := mt (isUnit_pow_iff hp).mp hP.not_isUnit
      obtain ⟨c,H,A,hA,d⟩ := ih G ⟨hg,_,hp',e⟩ hg
        (fun Q hq sq => Cavity.of_mul_pow hP.ne_zero (e ▸ h Q hq sq))
      exact ⟨c,H*P,A,hA,by rw [e,d,mul_pow]; ac_rfl⟩
    · obtain ⟨b,hb,hbd⟩ := vertical hP hs
      obtain ⟨G,e⟩ := hbd.trans hd
      rw [mul_comm] at e
      have hg := left_ne_zero_of_mul (e ▸ hne)
      have hb' : b ≠ 0 := by rintro rfl; rw [map_zero,mul_zero] at e; exact hne e
      obtain ⟨c,H,A,hA,d⟩ := ih G ⟨hg,_,hb,e⟩ hg
        (fun Q hq sq => Cavity.of_mul hq (sq b hb') (e ▸ h Q hq sq))
      exact ⟨c*b,H,A,hA,by rw [e,d,map_mul]; ac_rfl⟩
end Split

variable {R : Subring ℂ} [IsPrincipalIdealRing R] {p : ℕ}

lemma origin_fleck (hp : p ≠ 0) {F : R⟦X⟧} (hne : F ≠ 0)
    (h : ∀ P, Prime P → slanted P → Cavity p P F) :
    ∃ b, Fleck R p 1 (PowerSeries.map R.subtype F) b := by
  obtain ⟨c,H,A,ha,rfl⟩ := splitter hp hne h
  refine ⟨_,c,c.property,_,⟨H,rfl⟩,_,⟨A,rfl⟩,⟨?_,by intros; omega⟩,rfl,?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,ha,
      map_one]
  · rw [map_mul,map_mul,map_C,map_pow]; rfl

/-- Integral closure for taking roots in the fraction field. -/
lemma ink_of_fraction_root {K : Type*} [Field K] {i : ℂ⟦X⟧ →+* K}
    (hi : Function.Injective i) (hp : p ≠ 0) {G : ℂ⟦X⟧}
    (h : fraction (i.comp (PowerSeries.map R.subtype)) (i G))
    (hpow : G^p ∈ ink R) : G ∈ ink R := by
  let j := PowerSeries.map R.subtype
  have hj : Function.Injective j := map_injective R.subtype Subtype.val_injective
  obtain ⟨a,b,hb,e⟩ := h
  have eq : G * j b = j a := hi (by rw [map_mul]; exact e)
  obtain ⟨F,hF⟩ := hpow
  obtain ⟨t,ht⟩ := (pow_dvd_pow_iff_dvd hp).mp (show b^p ∣ a^p from
    ⟨F,hj (by rw [map_mul,map_pow,map_pow,hF, ← eq,mul_pow,mul_comm])⟩)

  rw [ht, map_mul, mul_comm _ (j t)] at eq
  exact ⟨t,mul_right_cancel₀ ((map_ne_zero_iff j hj).mpr hb) eq.symm⟩

private lemma ink_root_factor (hp : p ≠ 0) {G H A : ℂ⟦X⟧}
    (hg : G ∈ ink R) (hh : H ∈ ink R) (ha : A ∈ ink R)
    (hne : G ≠ 0) (e : G^p = H^p * A) :
    ∃ T ∈ ink R, T^p = A ∧ G = H*T ∧ T ≠ 0 := by
  let j := PowerSeries.map R.subtype
  have hj : Function.Injective j := map_injective R.subtype Subtype.val_injective
  have hn := left_ne_zero_of_mul (e ▸ (pow_ne_zero p hne))
  obtain ⟨g,rfl⟩ := hg
  obtain ⟨h,rfl⟩ := hh
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨t,ht⟩ := (pow_dvd_pow_iff_dvd hp).mp
    (show h^p ∣ g^p from ⟨a,hj (by rw [map_pow,map_mul,map_pow]; exact e)⟩)
  rw [ht, map_mul] at hne e ⊢
  rw [mul_pow] at e
  exact ⟨_,⟨t,rfl⟩,mul_left_cancel₀ hn e,rfl,right_ne_zero_of_mul hne⟩


lemma Fleck.value_zero (hp : p ≠ 0) {n} (hn : 0 < n) {G : ℂ⟦X⟧} {b}
    (h : Fleck R p n (G^p) b) (hg : G ∈ ink R) (hne : G ≠ 0) :
    b/p ∈ R := by
  obtain ⟨c,hc,H,hh,A,ha,ja,rfl,e⟩ := h
  rw [mul_comm (C c), mul_assoc] at e
  obtain ⟨T,ht,et,_,hnt⟩ := ink_root_factor hp hg hh
    (mul_mem (ink_C hc) ha) hne e
  have ez : constantCoeff T ^ p = c := by
    rw [← map_pow, et, map_mul, constantCoeff_C, ja.unit, mul_one]
  have hz : constantCoeff T ∈ R := by
    simpa only [coeff_zero_eq_constantCoeff] using mem_ink.mp ht 0
  rw [← ez,map_pow] at et
  obtain ⟨D,hd,rfl,eq,_⟩ := ink_root_factor hp ht (ink_C hz) ha hnt et
  have hnn : constantCoeff T ≠ 0 := by
    intro h0
    rw [h0,map_zero,zero_mul] at eq
    exact hnt eq
  have j := ja.root hp <| mul_left_cancel₀ hnn (by
    simpa using (congrArg constantCoeff eq.symm))
  rw [j.coeff_pow hn, mul_div_cancel_left₀ _ (by exact_mod_cast hp)]
  exact mem_ink.mp hd _

end OAI.NumberTheory.RankCircuits.XL.GK
