module

public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
import Mathlib.Algebra.Category.Grp.Injective

/-!
# The unit test

Consequence of the valuative residues principle: dlog of a nonzero non-unit
is not spanned integrally by dlogs of units. We choose an additive map on the
value group detecting this non-unit, by divisibility (the residue field has
characteristic zero).
-/

public section

namespace OAI.NumberTheory.Vojta.Geometry

namespace Dlog

variable {K κ : Type} [Field K] [Field κ] {O : ValuationSubring K}

/-- An additive map out of the value group, evaluated on field elements
(by convention returning zero at zero). -/
structure OrderMap (O : ValuationSubring K) (ord : K → κ) : Prop where
  vanishes : ∀ x, x ∈ O → x⁻¹ ∈ O → ord x = 0
  mul : ∀ x y : K, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y

lemma val_eq_one_iff (x : K) (hx : x ≠ 0) :
    O.valuation x = 1 ↔ x ∈ O ∧ x⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀]
  have h : 0 < O.valuation x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  rw [inv_le_one₀ h, le_antisymm_iff.symm]

private lemma factor {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [CharZero κ] (f : A →+ B) (g : A →+ κ) (h : ∀ a, f a = 0 → g a = 0) :
    ∃ e : B →+ κ, ∀ a, e (f a) = g a := by
  let p := f.toIntLinearMap
  let q := p.ker.liftQ g.toIntLinearMap (fun a ha => h a ha)
  have : Module.Injective ℤ κ := (Module.Baer.of_divisible κ).injective
  obtain ⟨e, he⟩ := Module.Injective.out
    (p.range.subtype ∘ₗ p.quotKerEquivRange.toLinearMap)
    (p.range.subtype_injective.comp p.quotKerEquivRange.injective) q
  refine ⟨e.toAddMonoidHom, fun a => ?_⟩
  exact he (p.ker.mkQ a)

open Additive in
lemma order_extend {A : Type} [AddCommGroup A] [CharZero κ]
    (f : A →+ Additive Kˣ) (g : A →+ κ)
    (h : ∀ a, O.valuation ((toMul (f a) : Kˣ) : K) = 1 → g a = 0) :
    ∃ ord, OrderMap O ord ∧ ∀ a, ord ↑(toMul (f a)) = g a := by
  classical
  let v := MonoidHom.toAdditive (Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom)
  obtain ⟨e, he⟩ := factor (v.comp f) g (by
    intro a ha
    exact h a (congrArg (fun x => ((toMul x : O.ValueGroupˣ) : O.ValueGroup)) ha))
  let ord (x : K) := if hx : x = 0 then (0 : κ) else e (v (ofMul (Units.mk0 x hx)))
  refine ⟨ord, ⟨?_, ?_⟩, ?_⟩
  · intro x hx hx'
    unfold ord
    split
    · rfl
    · rename_i hx0
      have h0 : v (ofMul (Units.mk0 x hx0)) = 0 :=
        toMul.injective <| Units.ext <| (val_eq_one_iff x hx0).mpr ⟨hx, hx'⟩
      rw [h0, map_zero]
  · intro x y hx hy
    unfold ord
    rw [dite_eq_right (mul_ne_zero hx hy), dite_eq_right hx, dite_eq_right hy,
      Units.mk0_mul, ofMul_mul, map_add, map_add]
  · intro a
    unfold ord
    rw [dite_eq_right (Units.ne_zero _), Units.mk0_val]
    exact he a

open Additive in
lemma exists_order_one (κ : Type) [Field κ] [CharZero κ] (x : K)
    (hn : ¬ (x ∈ O ∧ x⁻¹ ∈ O)) :
    ∃ ord : K → κ, OrderMap O ord ∧ ord x = 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, inv_zero] at hn
    exact hn ⟨O.zero_mem, O.zero_mem⟩
  let u := Units.mk0 x hx
  let f : ℤ →+ Additive Kˣ :=
    { toFun := fun n => ofMul (u ^ n)
      map_zero' := by simp
      map_add' := by simp [zpow_add] }
  have hpos : 0 < O.valuation x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  have hinj : Function.Injective (fun n : ℤ => O.valuation x ^ n) := by
    rcases lt_or_gt_of_ne (mt ((val_eq_one_iff x hx).mp) hn) with h|h
    · exact (zpow_right_strictAnti₀ hpos h).injective
    · exact (zpow_right_strictMono₀ h).injective
  obtain ⟨ord, hm, ho⟩ := order_extend (O := O) f (Int.castAddHom κ) (by
    intro n hn
    change O.valuation ↑(u ^ n) = 1 at hn
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀] at hn
    have he : n = 0 := hinj (hn.trans (zpow_zero _).symm)
    rw [he, map_zero])
  refine ⟨ord, hm, ?_⟩
  have : ord ↑(u ^ (1 : ℤ)) = (1 : ℤ) := ho 1
  rwa [zpow_one, Int.cast_one] at this

lemma residue_char_zero (k : Type) [Field k] [CharZero k] [Algebra k K]
    (hk : ∀ x, algebraMap k K x ∈ O) (red : O →+* κ) : CharZero κ := by
  let f := red.comp ((algebraMap k K).codRestrict O hk)
  constructor
  intro a b h
  exact Nat.cast_injective (R := k) (f.injective (by rwa [map_natCast, map_natCast]))

end Dlog

lemma DlogIsometry.unit (h : DlogIsometry) (k : Type) {K : Type}
    [Field k] [CharZero k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O) (x : K)
    (hx : dlog k x ∈ Submodule.span O (dlog k '' {y : K | y ∈ O ∧ y⁻¹ ∈ O})) :
    x ∈ O ∧ x⁻¹ ∈ O := by
  by_contra hn
  let red := IsLocalRing.residue O
  have := Dlog.residue_char_zero k hk red
  obtain ⟨ord, hm, ho⟩ := Dlog.exists_order_one (IsLocalRing.ResidueField O) x hn
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun O).mp hx
  have he := h.residue k O hk red ord hm.vanishes hm.mul
    (ι := Option t) Finset.univ (Option.elim · (-1) c) (Option.elim · x Subtype.val) (by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, neg_smul, one_smul,
        hc, neg_add_cancel])
  have hz (i : t) : ord i = 0 :=
    hm.vanishes _ (ht i.property).1 (ht i.property).2
  simp [Fintype.sum_option, hz, ho] at he

end OAI.NumberTheory.Vojta.Geometry
