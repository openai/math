module

public import OAI.NumberTheory.Langlands.LMS.Pricing.Kernel
public import OAI.NumberTheory.Langlands.LMS.Height.Jets
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Data.EReal.Inv
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Homogeneity of maximal pricing

Under radial homogeneity of the kernels in their first argument and
radial subhomogeneity of the price (for contractions), scaling any clock-
free certificate gives the other inequality. The same scaling construction
contributes the scaling operation needed for regularity of the final height.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Pricing.Range

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {I : Type*}

structure Radial (R : Range S I) : Prop where
  act {A B} (e : Row.Iso A B) {t} (ht : 0 < t) (x : S A) :
    S.act e (dilate t x) = dilate t (S.act e x)
  mul {A B} (x : S A) (y : S B) {t} (ht : 0 < t) :
    dilate t (S.mul x y) = S.mul (dilate t x) (dilate t y)
  fee {A} (i) (x : S A) {m} (hm : S.Split m) {t} (ht : 0 < t) :
    (R.k i).fee (dilate t x) m = t * (R.k i).fee x m
  det {A} (x : S A) : Det x

namespace Radial

variable {R : Range S I} [S.Cone] (h : R.Radial) {A : Row C} {t : ℝ}
include h

private def scale (ht : 0 < t) : S.Orbit →* S.Orbit where
  toFun := Quotient.lift (fun x => S.orbit (dilate t x.2)) (by
    rintro x y ⟨e, hx⟩
    exact S.orbit_eq_iff.mpr ⟨e, by rw [h.act e ht, hx]⟩)
  map_one' := by
    change S.orbit (dilate t (0 : S 1)) = _
    rw [dilate_zero]; rfl
  map_mul' := by
    intro u v
    cases u; rename_i x
    cases v; rename_i y
    change S.orbit (dilate t (S.mul x y)) = _
    rw [h.mul _ _ ht]; rfl

variable [Geometry S] (M : R.Model)

private theorem scale_cert (ht : 0 < t)
    (sub : ∀ {A} (x : S A), M.price (dilate t x) ≤ ↑t * M.price x)
    {x : S A} {i ε r} (hx : (M.cert i ε).has (S.orbit x) r) :
    (M.cert i (t * ε)).has (S.orbit (dilate t x)) (t * r) := by
  obtain ⟨n, hn, u, c, hu, D, z, m, he, hm, hf⟩ := hx
  cases u; rename_i y
  refine ⟨n, hn, S.orbit (dilate t y), t * c, M.Q.price_le.mp ?_, D, dilate t z, m,
    ?_, hm, ?_⟩
  · rw [EReal.coe_mul]
    exact (sub y).trans (mul_le_mul_of_nonneg_left (M.Q.price_le.mpr hu)
      (EReal.coe_pos.mpr ht).le)
  · have := congrArg (h.scale ht) he
    rw [map_mul, map_pow] at this
    exact this
  · rw [h.fee i z hm ht]
    linarith only [mul_le_mul_of_nonneg_left hf ht.le]

private theorem upgrade (ht : 0 < t)
    (sub : ∀ {A} (x : S A), M.price (dilate t x) ≤ ↑t * M.price x)
    (x : S A) :
    M.price (dilate t x) = ↑t * M.price x := by
  apply le_antisymm (sub x)
  by_contra! le
  obtain ⟨r, l, hr⟩ := EReal.exists_between_coe_real le
  rw [mul_comm, ← EReal.div_lt_iff (EReal.coe_pos.mpr ht) (EReal.coe_ne_top _),
    ← EReal.coe_div] at hr
  obtain ⟨i, ε, he, hx⟩ := M.get_cert hr
  have le := M.bound_cert (mul_pos ht he) (h.scale_cert M ht sub hx)
    (h.det (dilate t x)).near
  rw [mul_div_cancel₀ _ ht.ne', mul_zero, sub_zero] at le
  exact l.not_ge le

theorem hom
    (sub : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ {A} (x : S A),
      M.price (dilate t x) ≤ ↑t * M.price x)
    (x : S A) (ht : 0 ≤ t) :
    M.price (dilate t x) = ↑t * M.price x := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_dilate, M.price_split (.zero _), EReal.coe_zero, zero_mul]
  rcases le_total t 1 with lt | ge
  · exact h.upgrade M ht (sub ht lt) x
  · have hp := inv_pos.mpr ht
    have eq := h.upgrade M hp (sub hp (inv_le_one_of_one_le₀ ge)) (dilate t x)
    rw [dilate_dilate _ hp.le ht.le, inv_mul_cancel₀ ht.ne', one_dilate] at eq
    conv_rhs => rw [eq, ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ht.ne',
      EReal.coe_one, one_mul]

theorem jets {I' : Type*} {L : I' → LMS C}
    (sub : ∀ {t : ℝ}, 0 < t → ∀ {A} (x : S A),
      M.price (dilate t x) ≤ ↑t * M.price x) :
    Nonempty (Height.Jets (L := L) fun _ x => -M.price x) := by
  refine ⟨⟨(fun _ x b c =>
    ∃ i ε, 0 < ε ∧ c = (R.k i).cost ε ∧ (M.cert i ε).has (S.orbit x) (-b)),
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro A z x b hx
    rw [EReal.neg_lt_comm, ← EReal.coe_neg] at hx
    obtain ⟨i, ε, he, hx⟩ := M.get_cert hx
    exact ⟨_, (R.k i).cost_nonneg he, i, ε, he, rfl, hx⟩
  · rintro B z x b c ⟨i, ε, he, rfl, hx⟩ y hy
    have hp : Pair x y := ⟨h.det x, h.det y, hy.symm⟩
    rw [← EReal.neg_le_neg_iff, neg_neg, ← EReal.coe_neg, neg_add']
    exact M.bound_cert he hx hp.near
  · rintro B D z x b c ⟨i, ε, he, rfl, hx⟩ e
    exact ⟨i, ε, he, rfl, by rwa [S.orbit_act]⟩
  · rintro B z x b c ⟨i, ε, he, rfl, hx⟩
    refine ⟨i, ε, he, rfl, ?_⟩
    rw [two_mul, neg_add', S.orbit_mul]
    exact (M.cert i ε).mul hx hx
  · rintro B z x b c ⟨i, ε, he, rfl, hx⟩ u hu
    refine ⟨i, u * ε, mul_pos hu he, ?_, ?_⟩
    · unfold Kernel.cost
      field_simp
    · rw [← mul_neg]
      exact h.scale_cert M hu (sub hu) hx

open _root_.Filter BTMetric

omit [S.Cone] in
theorem lsc : LowerSemicontinuous (M.price (A := A)) := by
  intro x a ha
  obtain ⟨b, hab, hb⟩ := EReal.exists_between_coe_real ha
  obtain ⟨r, hbr, hr⟩ := EReal.exists_between_coe_real hb
  obtain ⟨i, ε, he, hx⟩ := M.get_cert hr
  let f (y : S A) := shift y (rk x - rk y)
  have cf : Continuous f :=
    continuous_shift.comp (continuous_id.prodMk (continuous_const.sub continuous_rk))
  let g y := r - (R.k i).cost ε * dist x (f y) ^ 2
  have cg : Continuous g :=
    continuous_const.sub (continuous_const.mul ((continuous_const.dist cf).pow 2))
  have h0 : b < g x := by
    simpa [g, f] using EReal.coe_lt_coe_iff.mp hbr
  refine (Tendsto.eventually (cg.tendsto x) (lt_mem_nhds h0)).mono fun y hy => ?_
  have hp : Pair x (f y) :=
    ⟨h.det x, h.det (f y), by unfold f; rw [rk_shift, S.mass]; ring⟩
  have le : ↑(g y) ≤ M.price (f y) := M.bound_cert he hx hp.near
  rw [show M.price (f y) = M.price y from M.price_shift y _] at le
  exact (hab.trans (EReal.coe_lt_coe_iff.mpr hy)).trans_le le

end Radial

end OAI.NumberTheory.Langlands.LMS.Pricing.Range
