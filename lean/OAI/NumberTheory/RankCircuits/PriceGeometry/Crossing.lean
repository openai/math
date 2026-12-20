module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Cut
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Extraction
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Energy

/- Adapted from `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing`. -/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ}

variable {na : Bool} {k : ℝ} (p : QPrice S v na k)
open scoped Classical

lemma finite_cross (X Y R R' : Type) [Fintype X] [Fintype Y] [Fintype R] [Fintype R']
    (f : Cut v X Y R) (g : Cut v X Y R')
    (he : f.eval + g.eval ∘ flipY = tmul (wire X K) (wire Y K))
    (x y z w a b c d : S) {N t u r s : ℝ} (hN : 0 < N)
    (ht : 0 < t) (hu : 0 < u) (hr : 0 < r) (hs : 0 < s)
    (hX : t = vol X / N) (hY : u = vol Y / N)
    (hR : r = vol R / N) (hR' : s = vol R' / N) :
    p.dist x y * t + p.dist z w * u ≤
      max (charge p.dist x y z w a b t u r)
          (charge p.dist x y w z c d t u s) + p.width {x,y,z,w} * log 2 / N := by
  subst t u r s
  have aux {A : Type} (h : 0 < vol A / N) : Nonempty A := by
    by_contra! he
    simp [vol] at h
  have := aux ht
  have := aux hu
  have := aux hr
  have := aux hs
  have h := le_trans
    (p.val_add_le (s:={x,y,z,w}) (by simp) ?_ f.eval (g.eval ∘ flipY))
    (add_le_add_left (max_le_max (estimate p f x y z w a b) (estimate_flip p g x y z w c d)) _)
  rw [he, p.val_tmul, p.val_wire, p.val_wire, ← WithBot.coe_max] at h
  · rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h
    simpa only [charge, div_mul_eq_mul_div, ← mul_div_assoc, ← add_div,
      max_div_div_right hN.le] using div_le_div_of_nonneg_right h hN.le
  · refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    all_goals refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    all_goals exact (Layout.supp_atom ..).trans (by simp)

public theorem crossing (int : ∀ n : ℤ, v n ≤ 1)
    (x y z w : S) (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hl : -(t^2 + u^2) < δ) (hr : δ < t^2 + u^2)
    (a b c d : S) :
    t * p.dist x y + u * p.dist z w ≤
      max (charge p.dist x y z w a b t u √(t^2+u^2+δ))
          (charge p.dist x y w z c d t u √(t^2+u^2-δ)) := by
  obtain ⟨H,E,s, _, hx,hy,hp,hm⟩ := exists_scaled_dimensions t u δ ht hu hl hr
  have hN := tendsto_natCast_atTop_atTop (R:=ℝ) |>.const_mul_atTop
    (log_pos (by norm_num : (1:ℝ)<2))
  rw [mul_comm t, mul_comm u, ← add_zero (max _ _)]
  unfold charge
  apply le_of_tendsto_of_tendsto ((hx.const_mul _).add (hy.const_mul _))
    (((((hx.mul_const _).add (hy.mul_const _)).add (hp.mul_const _)).max
      (((hx.mul_const _).add (hy.mul_const _)).add (hm.mul_const _))).add
        (tendsto_const_nhds.div_atTop (a:=p.width {x,y,z,w} * log 2) hN))
  filter_upwards [hx.eventually_const_lt ht, hy.eventually_const_lt hu,
    hp.eventually_const_lt (sqrt_pos.mpr (by linarith only [hl])),
    hm.eventually_const_lt (sqrt_pos.mpr (by linarith only [hr])),
    hN.eventually (eventually_gt_atTop 0)] with n hx hy hp hm hn
  obtain ⟨B,hB⟩ := pairing_left_inverse (H n)
  have h := coefficientIdentity_of_truncated
    (truncatedIdentity_of_laurent laurentCrossingIdentity)
  obtain ⟨F,hF⟩ := exists_integral_factors h
    (fun i j hij => by simp [pairing, stateMinor, Ne.symm hij]) (H n) (E n) (s n) B hB
  refine finite_cross p _ _ _ _
    ⟨fun i a k => F.plusLeft i a k, fun j b k => F.plusRight j b k,
      fun _ _ _ => int _, fun _ _ _ => int _⟩
    ⟨fun i a k => F.minusLeft i a k, fun j b k => F.minusRight j b k,
      fun _ _ _ => int _, fun _ _ _ => int _⟩ ?_
    x y z w a b c d hn hx hy hp hm ?_ ?_ ?_ ?_
  · funext ⟨⟨i,j⟩,r,s⟩
    by_cases he : r = s <;> by_cases he' : i = j <;>
      simpa [wire, Cut.eval, flipY, Factors.entry, he, he'] using
        congrArg (Int.cast : ℤ → K) (hF i j r s)
  all_goals rw [logb, div_div, vol, Nat.card_eq_fintype_card]
  · rw [Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]

end OAI.NumberTheory.RankCircuits.Geo
