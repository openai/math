module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Dusk

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

variable (hq : q.val = 2)
include hq

lemma binary (u : ℤ_[q]) : PadicInt.toZMod u = 0 ∨ PadicInt.toZMod u = 1 := by
  suffices ∀ x : ZMod q, x = 0 ∨ x = 1 by exact this _
  obtain ⟨_,_⟩ := q; cases hq
  exact (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide)

lemma binary_even {u : ℤ_[q]} (h : PadicInt.toZMod u = 0) : (2 : ℤ_[q]) ∣ u := by
  have e : (q.val : ℤ_[q]) = 2 := by rw [congrArg (Nat.cast : ℕ → ℤ_[q]) hq]; norm_num
  rw [← e]
  exact (PadicInt.norm_lt_one_iff_dvd _).mp (padic_zero_iff.mp h)

lemma binary_split {u : ℤ_[q]} (h : ‖u‖ = 1) :
    ∃ b : ℤ_[q], u = 1 + 4*b ∨ -u = 1 + 4*b := by
  have odd := (binary hq u).resolve_left fun e => (padic_zero_iff.mp e).ne h
  obtain ⟨a,ha⟩ := binary_even hq (u := u-1) (by rw [map_sub,odd,map_one,sub_self])
  rcases binary hq a with e|e
  · obtain ⟨b,rfl⟩ := binary_even hq e
    exact ⟨b,.inl (by linear_combination ha)⟩
  · obtain ⟨b,hb⟩ := binary_even hq (u := a-1) (by rw [map_sub,e,map_one,sub_self])
    exact ⟨-b-1, .inr (by linear_combination -ha - 2*hb)⟩

omit hq in
lemma pale {u : ℤ_[q]} (hu : ‖u‖ = 1) {b : ℤ_[q]} (h : u = 1 + 4*b)
    {x : QL q} (hx : x^2 = ink q u) {g} (hg : g ∈ inertia q) : g x = x := by
  let a := (x-1)/2
  have e : a^2 = ink q b + -a := by
    rw [h,map_add,map_one,map_mul,map_ofNat] at hx
    unfold a; linear_combination hx/4
  have ha : ‖a‖ ≤ 1 := by
    by_contra! hn
    have hh := IsUltrametricDist.norm_add_le_max (ink q b) (-a)
    rw [← e,norm_pow,ink_norm,norm_neg,max_eq_right ((PadicInt.norm_le_one b).trans hn.le)] at hh
    nlinarith
  have hs : (g x)^2 = x^2 := by
    rw [← map_pow,hx,ink,IsScalarTower.algebraMap_apply _ ℚ_[q],AlgEquiv.commutes]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right fun ne => ?_
  have diff : g a - a = -x := by
    unfold a; rw [map_div₀,map_sub,map_one,map_ofNat,ne]; ring
  have hlt := (mem_inertia_iff q).mp hg a ha
  rw [diff,norm_neg] at hlt
  have t := congrArg norm hx
  rw [norm_pow,ink_norm,hu] at t
  nlinarith [norm_nonneg x]

lemma align_rat {a : ℚ_[q]} (ha : a ≠ 0) :
    ∃ d : ℚ, d ≠ 0 ∧ (∀ l : Nat.Primes, 3 ≤ l.val → ‖(d : QL l)‖ = 1) ∧
      ∀ x : QL q, x^2 = algebraMap _ _ a / d → ∀ g ∈ inertia q, g x = x := by
  let D := (q.val : ℚ)^a.valuation
  have hD : D ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr q.2.ne_zero)
  have odd (l : Nat.Primes) (hl : 3 ≤ l.val) : ‖(D : QL l)‖ = 1 := by
    unfold D
    rw [Rat.cast_zpow,Rat.cast_natCast,norm_zpow,
      norm_nat_unit l (not_dvd (apart hl hq)),one_zpow]
  have norm : ‖a/D‖ = 1 := by
    rw [norm_div,div_eq_one_iff_eq
      (norm_ne_zero_iff.mpr (Rat.cast_ne_zero.mpr hD)),Padic.norm_eq_zpow_neg_valuation ha]
    unfold D
    rw [Rat.cast_zpow,Rat.cast_natCast,norm_zpow,Padic.norm_p,zpow_neg,inv_zpow]
  let u : ℤ_[q] := ⟨a/D,norm.le⟩
  have hu : ‖u‖ = 1 := norm
  have eq : ink q u = algebraMap _ _ a / D := by
    rw [ink,IsScalarTower.algebraMap_apply _ ℚ_[q]]
    change algebraMap _ _ (a / D) = _
    rw [map_div₀,map_ratCast]
  obtain ⟨b,e|e⟩ := binary_split hq hu
  · exact ⟨D,hD,odd,fun x h _ => pale hu e (h.trans eq.symm)⟩
  · refine ⟨-D,neg_ne_zero.mpr hD,fun l hl => by rw [Rat.cast_neg,norm_neg,odd l hl],
      fun x h _ => pale ((norm_neg u).trans hu) e ?_⟩
    rw [h,Rat.cast_neg,div_neg,map_neg,eq]

lemma adjust_two (hp : 3 ≤ p.val) (V : GRep p) (hv : Settled V) :
    ∃ W, Spun V W ∧ Settled W ∧ (W.bar.here q).Mild := by
  by_cases hm : (V.bar.here q).Mild
  · exact ⟨V,self V,hv,hm⟩
  unfold LRes.Mild at hm
  obtain ⟨hs,h⟩ := Classical.not_imp.mp hm
  obtain ⟨y,a,hy,ha,acts⟩ := dusk_root hp hq hs (fun ht => h ⟨ht,dusk_trace hp hq _⟩)
  have han : a ≠ 0 := by
    rintro rfl; rw [map_zero] at ha; exact hy (sq_eq_zero_iff.mp ha)
  obtain ⟨d,hd,odd,fix⟩ := align_rat hq han
  obtain ⟨W,z,hz,sp⟩ := spin V hd
  refine ⟨W,spun_of sp, fun l hl => by rw [sp.unit_trace hl hz (odd l hl)]; exact hv l hl,
    fun _ => ⟨?_,dusk_trace hp hq _⟩⟩
  intro w hw
  have ex := fix (y / via q z) (by rw [div_pow,ha,via_sq hz]) w (wild_le_inertia q hw)
  rw [map_div₀,
    div_eq_div_iff ((map_ne_zero w).mpr sp.local_ne) sp.local_ne] at ex
  rcases acts w hw with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₂] at ex
    rw [sp.plus (mul_left_cancel₀ hy ex.symm),h₁]
  · rw [h₂,neg_mul,← mul_neg] at ex
    rw [sp.minus (mul_left_cancel₀ hy ex.symm),h₁,neg_neg]

omit hq

theorem twist_law : Twist where
  find hp V hu := by
    obtain ⟨U,h₁,su⟩ := adjust_odd hp V hu
    let q : Nat.Primes := ⟨2,Nat.prime_two⟩
    obtain ⟨W,h₂,sw,m⟩ := adjust_two (q := q) rfl hp U su
    obtain ⟨z,sp⟩ := h₁.trans h₂
    obtain ⟨d,hd⟩ := sp.rat
    have hn : d ≠ 0 := by
      rintro rfl; rw [Rat.cast_zero] at hd; exact sp.ne (sq_eq_zero_iff.mp hd)
    refine ⟨W,d,hn,?_,sp.adequate,fun y hy => sp.rule' (hy.trans hd.symm)⟩
    intro l hl
    rcases l.2.two_le.eq_or_lt with e|e
    · rwa [show l = q from Subtype.ext e.symm]
    · exact odd_mild e hl (sw _ e)
