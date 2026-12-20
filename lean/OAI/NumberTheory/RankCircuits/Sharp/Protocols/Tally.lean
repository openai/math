module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Raw

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

namespace Plan
variable (p : Plan K)

/-- Single sensor fee estimate in working units. -/
theorem sensor_fee (i) :
    p.h * ((p.band i).feeG (p.w i) + 100 / (p.band i).a * (wt K * p.error i)) ≤
    p.refCost i + p.price i * p.limit i + (100 * p.C) * (p.u * p.error i) := by
  rw [mul_add, Band.feeG_eq _ K, mul_add]
  apply add_le_add
  · apply add_le_add (le_refl _)
    rw [show wt K * (p.band i).mu = (p.band i).mu / dimℚ K by unfold wt; ring,
      ←mul_assoc, p.price_eq, mul_assoc]
    change p.price i * (p.u * p.ideal i) ≤ _
    rw [limit,shelf]
    gcongr
    · exact (p.price_bound i).1.le
    · exact p.u_pos.le
    · cash only
  · unfold h u wt
    lcash only [p.good.lower i]

/-- Message entropy cap. -/
def cap := p.u * p.size

variable {p} [Fintype N]

namespace Raw
variable {ι : K →+* F} (a : p.Raw P ι N)

theorem base (i) :
    lanes N * (p.shelf i - 9 * p.error i) ≤
    log (a.s i).card - lanes N * (p.band i).ell := by
  unfold shelf ideal error
  cash only [(a.letters i).size]

variable [Nonempty N]

theorem entropy :
    p.cap + ∑ i, p.limit i ≤ p.t.eu K N * a.x.e + 9 * p.eps := by
  have b : lanes N * (p.size + ∑ i, (p.shelf i - 9 * p.error i)) ≤ a.x.e := by
    rw [a.ok.e,p.log_card,mul_add,Finset.mul_sum]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => a.base i)
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left b (by lcash only))
    (mul_le_mul_of_nonneg_left p.errors (by norm_num)))
  simp_rw [limit]
  rw [p.emul,cap,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
  exact le_of_eq (by ring)

theorem liquid :
    p.t.hu N * a.x.liquid (p.ticket ι a.msg) ≤
    p.θ * p.cap + ∑ i, (p.refCost i + p.price i * p.limit i) + 100 * p.C * p.eps := by
  have b := a.ok.liquid p.depth p.depth_pos p.cue (by
    intro i l σ
    obtain ⟨c,e⟩ := p.good.forecast i σ
    exact ⟨fun z => c (z l),fun m => e (m l)⟩)
  apply (mul_le_mul_of_nonneg_left b (by lcash only)).trans
  rw [p.cue_cost,mul_add,p.hmul,Finset.mul_sum,add_assoc]
  apply add_le_add
  · rw [cap,mul_left_comm p.θ,←mul_assoc p.u,←p.postage_eq,
      mul_assoc p.h,←p.hmul (N := N),rate]
    exact le_of_eq (by ring)
  · apply (Finset.sum_le_sum fun i _ => p.sensor_fee i).trans
    rw [Finset.sum_add_distrib,←Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left p.errors (by lcash only))

end Raw
end Plan

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
