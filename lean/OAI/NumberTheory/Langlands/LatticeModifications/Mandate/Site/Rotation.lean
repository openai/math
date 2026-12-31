module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.FanColor
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Rotation
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.WheelTint

/-!
# Rotation eligibility

The same hub color in each slot provides the two stocks behind the
price. Horizontal width may use all colors, with nonnegative (not
necessarily positive) coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}

namespace Site

lemma bleed_paint (P : Site l y) (G : Face) (x) :
    S.clock.bleed (P.t.sched.paint G x) = P.polar G x :=
  S.clock.bleed_tint (fun i : G => P.t.side i) _ _

lemma le_supply {x : P.F → ℝ} (hx : 0 ≤ x) (c : P.F) {j} (hc : (c:Col).1 = j)
    (hk : P.t.colors c = P.hub) :
    x c ≤ Worth.supply P.t P.hub x j := by
  classical
  unfold Worth.supply
  refine le_trans ?_ (Finset.single_le_sum ?_ (Finset.mem_univ c))
  · rw [ite_eq_left ⟨hc,hk⟩]
  · intro i _
    exact ite_nonneg (hx i) le_rfl


lemma Good.turn (h : P.Good) {Ω : Worth.Mask S} {e : Eagle P.s Ω}
    (he : e.Valid) (hr : e.rent = P.rent) :
    Worth.Turn P.t P.F e P.feather.paint where
  valid := he
  panels := h.pos_totalDim
  positive := h.dim
  ap _ _ := Feather.paint_ap ..
  total x j := by
    rw [Feather.paint_total, P.bleed_paint]
    rfl
  hub := by
    refine ⟨P.hub,h.spans,?_⟩
    intro x j hx _ hw
    rw [he.wide, hr] at hw
    rw [mul_min_of_nonneg _ _ h.fuel_pos.le]
    have u := hw.x
    have v := hw.y
    rw [Feather.paint_ap, Feather.paint_mx] at u
    rw [Feather.paint_ap, Feather.paint_my] at v
    exact lt_min
      (u.trans_le (mul_le_mul_of_nonneg_left
        (le_supply hx P.i' (h.slot_x P.i.property) rfl) h.fuel_pos.le))
      (v.trans_le (mul_le_mul_of_nonneg_left
        (le_supply hx P.j' (h.slot_y P.j.property) h.hub) h.fuel_pos.le))

end Site
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
