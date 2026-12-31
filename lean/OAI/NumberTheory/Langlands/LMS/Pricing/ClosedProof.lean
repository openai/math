module

public import OAI.NumberTheory.Langlands.LMS.ClosedAPI
public import OAI.NumberTheory.Langlands.LMS.Pricing.Desk

/-! # Sum closure via any maximal pricing -/

public section

namespace OAI.NumberTheory.Langlands.LMS.Pricing

universe u v

theorem issue_closed [JTheory.{u}]
    (geom : ∀ (C : Ac.{u}) [Tensor C] [Rows C] (G : LMS C), Geometry G)
    (push : ∀ (C : Ac.{u}) [Tensor C] [Rows C] (G : LMS C) [G.Cone], PushLaws G) :
    HaveClosed.{u,v} := by
  constructor
  intro C _ _ I G _ _ n hn L R Q p₀ s₀ hQ
  let := geom C G
  let := push C G
  let D : Desk G I := ⟨n, hn, L, R, p₀, s₀, hQ.cases⟩
  obtain ⟨M, hM⟩ := D.open_book hQ
  let Q' : Quotes G := {
    cap := fun x c => M.price x ≤ c
    split := fun hm => by rw [M.price_split hm, EReal.coe_zero]
    mul := fun hx hy => by rw [M.price_mul, EReal.coe_add]; exact add_le_add hx hy
  }
  refine ⟨Q', ⟨hQ.cases, ?_⟩, ⟨?_, ?_⟩, fun _ x c => hM x c⟩
  · intro A x m c hx hm s hs
    suffices D.rate s x m ≤ c by
      rw [Desk.rate, home_eq, home_eq] at this
      exact this
    exact EReal.coe_le_coe_iff.mp ((M.fee_le ⟨s, hs⟩ x hm).trans hx)
  · intro A B e x c hx
    change M.price _ ≤ _
    rwa [M.price_act]
  · have hd {A} (x : G A) : Det x :=
      Pure.centered _ (by rw [rk_shift, G.mass]; ring)
    intro A B h x y c d hx hy
    change M.price _ ≤ _
    have eq : (A.dim * c + B.dim * d) / h.sum.dim = p h * c + q h * d := by
      unfold p q
      ring
    rw [M.price_sum h (hd x) (hd y), eq, EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hx
        (EReal.coe_nonneg.mpr (div_nonneg A.dim_pos.le h.sum.dim_pos.le)))
      (mul_le_mul_of_nonneg_left hy
        (EReal.coe_nonneg.mpr (div_nonneg B.dim_pos.le h.sum.dim_pos.le)))

end OAI.NumberTheory.Langlands.LMS.Pricing
