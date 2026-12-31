module

public import OAI.NumberTheory.Langlands.LMS.Pricing.Desk
import OAI.NumberTheory.Langlands.LMS.Pricing.Range.Radial.PriceHom
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Degree from a desk price

Everything but supermodularity (the comparison argument) in assembling
the height.
-/

@[expose] public section

noncomputable section

universe u
namespace OAI.NumberTheory.Langlands.LMS.Pricing.Desk

open Langlands

open Height

variable {C : Ac.{u}} [Tensor C] [Rows C] {I : Type*} {G : LMS C} {A B : Row C}

theorem push_zero [G.Cone] (x : G A) (t) : push t 0 x = dilate t x := by
  rw [push, coneAdd_comm, coneAdd_zero]

variable [G.Cone] [G.Pure] [JTheory.{u}] [PushLaws G] (D : Desk G I)

private theorem radial : D.range.Radial where
  act e t _ x := by rw [← push_zero, ← PushLaws.act, act_zero, push_zero]
  mul x y t _ := by
    simpa only [mul_zero_zero, push_zero] using PushLaws.mul t 0 x 0 y
  fee s x m _ t ht := D.rate_dilate s.1 x m ht.le
  det x := Pure.centered _ (by rw [rk_shift, G.mass]; ring)

variable [Geometry G] (M : D.range.Model)

omit [JTheory] in
private theorem nadd {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -(a + b) = -a + -b :=
  EReal.neg_add (.inl (ne_bot_of_le_ne_bot (by simp) ha))
    (.inr (ne_bot_of_le_ne_bot (by simp) hb))

omit [JTheory] in
private theorem pm (a b : EReal) : a * -b = -(a * b) := by
  rw [mul_comm, EReal.neg_mul, mul_comm]

def d (x : G A) : EReal :=
  -M.price x + ↑((home G).J x (D.p A))

theorem d_zero (A : Row C) : D.d M (0 : G A) = 0 := by
  rw [d, M.price_split (.zero A), (home G).laws.J_zero_left, EReal.coe_zero, neg_zero, zero_add]

theorem d_act (e : A.Iso B) (x : G A) : D.d M (G.act e x) = D.d M x := by
  rw [d, d, M.price_act, ← D.p.act e, (home G).laws.J_act]

theorem d_shift (x : G A) (t : ℝ) :
    D.d M (shift x t) = D.d M x + ↑(t * rk (D.p A)) := by
  rw [d, d, M.price_shift, (home G).laws.J_shift_left, EReal.coe_add, add_assoc]

theorem d_mul (x : G A) (y : G B) :
    D.d M (G.mul x y) = D.d M x + D.d M y + ↑(rk x * rk (D.p B) + rk y * rk (D.p A)) := by
  unfold d
  rw [M.price_mul, D.p.mul, (home G).laws.J_mul, EReal.coe_add, EReal.coe_add,
    nadd (M.nonneg x) (M.nonneg y), ← add_assoc, add_add_add_comm]

private theorem fee_sum (h : A.Same B) (x : G A) (y : G B) :
    ↑h.sum.dim * M.price (G.sum h x y) = ↑A.dim * M.price x + ↑B.dim * M.price y := by
  rw [M.price_sum h (D.radial.det x) (D.radial.det y), coe_distrib h.sum.dim_pos.le,
    ← mul_assoc, ← mul_assoc, ← EReal.coe_mul, ← EReal.coe_mul, Pricing.p, q,
    mul_div_cancel₀ _ h.sum.dim_ne_zero, mul_div_cancel₀ _ h.sum.dim_ne_zero]

theorem d_sum (h : A.Same B) (x : G A) (y : G B) :
    ↑h.sum.dim * D.d M (G.sum h x y) = ↑A.dim * D.d M x + ↑B.dim * D.d M y := by
  unfold d
  rw [coe_distrib h.sum.dim_pos.le, pm, D.fee_sum, D.p.sum, ← EReal.coe_mul,
    (home G).laws.J_sum, nadd, EReal.coe_add, add_add_add_comm,
    coe_distrib A.dim_pos.le, coe_distrib B.dim_pos.le, pm, pm, EReal.coe_mul, EReal.coe_mul]
  · exact mul_nonneg (EReal.coe_pos.mpr A.dim_pos).le (M.nonneg x)
  · exact mul_nonneg (EReal.coe_pos.mpr B.dim_pos).le (M.nonneg y)

theorem upper (x : G A) : D.d M x ≤ pairing x (D.p A) := by
  rw [d, home_eq]
  have := EReal.neg_le_neg_iff.mpr (M.nonneg x)
  rw [neg_zero] at this
  exact (add_le_add this le_rfl).trans_eq (zero_add _)

theorem ne_top (x : G A) : D.d M x ≠ ⊤ :=
  ((D.upper M x).trans_lt (EReal.coe_lt_top _)).ne

theorem usc (A) : UpperSemicontinuous (D.d M (A := A)) := by
  refine usc_add (f := fun x => -M.price x) ?_ ?_
  · intro x a ha
    exact (D.radial.lsc M x _ (EReal.neg_lt_comm.mp ha)).mono fun _ h =>
      EReal.neg_lt_comm.mpr h
  · simp only [home_eq]
    exact continuous_id.pairing continuous_const

structure Success : Prop where
  curve : CurveLaw G
  supermod {A : Row C} (s) (z : ∀ i, D.L i A) :
    Supermodular fun x => D.d M x + ↑(charge D.n D.R s z x)

namespace Success

variable {D M} (h : D.Success M)
include h

theorem concave (A) : EGeoConcave (D.d M (A := A)) := by
  refine h.curve _ _ (D.ne_top M) (D.usc M A) (D.d_shift M) ?_
  simpa [charge] using h.supermod ∅ (fun i => 0 : ∀ i, D.L i A)

private theorem shrink {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (x : G A) :
    ↑t * D.d M x ≤ D.d M (dilate t x) := by
  by_cases hx : D.d M x = ⊥
  · rw [hx, EReal.coe_mul_bot_of_pos ht]
    exact bot_le
  have eq := EReal.coe_toReal (D.ne_top M x) hx
  have hz : ((0 : ℝ) : EReal) ≤ D.d M (0 : G A) := by rw [EReal.coe_zero, D.d_zero]
  have := h.concave A hz eq.le ht.le ht'
  rwa [mul_zero, zero_add, EReal.coe_mul, eq, interp_zero_left x ht.le ht'] at this

omit [JTheory] h in
private theorem strip {a b : EReal} {c : ℝ} (h : a + ↑c ≤ b + ↑c) : a ≤ b := by
  have := add_le_add h (le_refl ((-c : ℝ) : EReal))
  simpa only [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] using this

theorem price_dilate (x : G A) {t : ℝ} (ht : 0 ≤ t) :
    M.price (dilate t x) = ↑t * M.price x := by
  refine D.radial.hom M (fun hs hs' _ z => EReal.neg_le_neg_iff.mp ?_) x ht
  have := h.shrink hs hs' z
  rw [d, coe_distrib hs.le, pm, ← EReal.coe_mul, d, (home G).laws.J_dilate _ _ hs.le] at this
  exact strip this

theorem d_dilate (x : G A) {t : ℝ} (ht : 0 ≤ t) :
    D.d M (dilate t x) = ↑t * D.d M x := by
  rw [d, h.price_dilate x ht, (home G).laws.J_dilate _ _ ht, d,
    coe_distrib ht, pm, EReal.coe_mul]

def height : Height G D.n D.L D.R where
  d := D.d M
  top A := rk (D.p A)
  ne_top := D.ne_top M
  d_zero := D.d_zero M
  d_shift := D.d_shift M
  d_dilate := h.d_dilate
  usc := D.usc M
  ref_supermod := h.supermod
  d_act := D.d_act M
  d_sum := D.d_sum M
  top_mul A B := by rw [D.p.mul, rk_mul]
  le_d_mul x y := (D.d_mul M x y).ge

theorem regular [TorqueLaws C] : h.height.Regular := by
  have heq : (h.height.adjBar ∅ : TestFn G D.L EReal) =
      fun {A} _ x => -M.price x + ↑(1 * ((home G).J x (D.p A) - rk x * rk (D.p A))) := by
    funext A z x
    rw [adjBar, adj_empty, adjTop, Finset.sum_empty, add_zero, one_mul,
      EReal.coe_sub, sub_eq_add_neg, sub_eq_add_neg, ← add_assoc]
    rfl
  have hu := D.radial.jets (L := D.L) M (fun ht _ x => (h.price_dilate x ht.le).le)
  have hj : Nonempty (Jets (h.height.adjBar ∅)) := by
    obtain ⟨J⟩ := hu
    rw [heq]
    exact ⟨J.add (radius (home G) 1 (fun {A} _ => D.p A)
      (fun e _ => (D.p.act e).symm) (fun _ => D.p.mul ..))⟩
  obtain ⟨cert⟩ := (jets_iff ..).mp hj
  exact regular_of_empty _ cert

end Success

theorem finish [TorqueLaws C]
    (good : ∀ M, D.Success M)
    {q : Quotes G} (hq : q.Budget D.n D.R D.p D.base) :
    ∃ H : Height G D.n D.L D.R, H.Exact ∧ H.Regular ∧ q.Realized D.p H := by
  obtain ⟨M, hm⟩ := D.open_book hq
  have h := good M
  refine ⟨h.height, ⟨D.d_mul M⟩, h.regular, (fun _ => rfl), D.upper M, ?_⟩
  intro A x c hc
  change _ ≤ D.d M x
  rw [d, home_eq, EReal.coe_sub, sub_eq_add_neg, add_comm]
  exact add_le_add (EReal.neg_le_neg_iff.mpr (hm x c hc)) le_rfl

theorem finish_neutral [TorqueLaws C]
    (good : ∀ M, D.Success M) (hp : D.p = 0)
    {q : Quotes G} (hq : q.Balanced D.n D.R) :
    ∃ H : Height G D.n D.L D.R, H.Exact ∧ H.Regular ∧ H.Neutral ∧
      ∀ {A : Row C} {x : G A} {c}, q.cap x c → H.h x ≤ c := by
  have hb : q.Budget D.n D.R D.p D.base := by
    refine ⟨D.cases, ?_⟩
    intro A x m c hx hm s _
    have := hq hx hm s
    rwa [← D.neutral _ hp, rate, home_eq, home_eq] at this
  obtain ⟨H, he, hr, top, upper, lower⟩ := D.finish good hb
  refine ⟨H, he, hr, ⟨?_, ?_⟩, ?_⟩
  · intro A x
    simpa [hp] using upper x
  · intro A
    simpa [hp] using top A
  · intro A x c hx
    unfold Height.h
    rw [EReal.neg_le]
    simpa [hp] using lower hx

end OAI.NumberTheory.Langlands.LMS.Pricing.Desk
