module
public import OAI.NumberTheory.RankCircuits.Flags.Iso

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA

open Growth Arena Arena.Pt

variable {g : Scale} {A : Arena g} {V : A.Obj}

namespace Margin
variable {d b r q X : V.Pt}

private lemma add_left (T X Y : V.Pt) : (T+X).d (T+Y) ≤ X.d Y := by
  simpa using T.d_add T X Y

/-- Through a common independent ray. Entropy cost upper bound before passive prox. -/
lemma swap_cost (m c : V.Pt) (h : 0 ≤ d.pair r) :
    (m + (c + d)).d (m + (c + r)) ^ 2 ≤ d.norm^2 + r.norm^2 :=
  (pow_le_pow_left₀ (d_nonneg ..) ((add_left ..).trans (add_left ..)) _).trans
    (by rw [d_sq]; cash)

lemma pair_nonpos (opp : d + b = 0) (h : 0 ≤ X.pair b) : X.pair d ≤ 0 := by
  have k := pair_superadd d b X
  rw [opp, pair_comm d, pair_comm b] at k
  simpa using (le_trans (le_add_of_nonneg_right h) k)

lemma recoil (opp : d + b = 0) (size : b.norm^2 = d.norm^2)
    (hd : 0 ≤ X.pair d) (hb : 0 ≤ X.pair b) : X+d+b = X := by
  have k := pair_superadd d b (X+d)
  rw [opp,pair_comm d,pair_comm b] at k
  have mid := pair_superadd X d d
  have t := pair_superadd (X+d) b X
  have s := pair_superadd X d X
  rw [pair_comm d] at s
  rw [pair_comm b] at t
  rw [← d_eq_zero, ←sq_nonpos_iff, d_sq, norm_add_sq, norm_add_sq]
  simp only [pair_self] at *
  simp at k
  cash

/-- Pivot after passive prox. -/
lemma pivot (σ : V.Aut)
    (swap : σ d = r) (swap' : σ r = d)
    (opp : d + b = 0) (size : b.norm^2 = d.norm^2)
    (hd : 0 ≤ X.pair d) (hb : 0 ≤ X.pair b) (hr : r.norm^2 ≤ X.pair r)
    (h : 0 ≤ d.pair r)
    (cost : (σ X).d X ^ 2 ≤ d.norm^2 + r.norm^2) :
    σ X + r + b = X := by
  have id : X + d = σ X + r := by
    rw [← d_eq_zero, ← sq_nonpos_iff]
    refine (d_add_sq ..).trans ?_
    rw [d_comm X, d_sq d, show (σ X).pair r = X.pair d by rw [← swap,σ.pair],
      show (σ X).pair d = X.pair r by rw [← swap',σ.pair]]
    cash [show r.norm = d.norm by rw [← swap,σ.norm], pair_nonpos opp hb]
  rw [← id,recoil opp size hd hb]

lemma save {Y : V.Pt} (recovery : Y + r + b = X) (hq : q.norm^2 ≤ Y.pair q) (P : V.Pt) :
    (P + q + r + b).d X ^ 2 ≤ P.d Y ^ 2 + 2 * P.pair q - q.norm^2 := by
  rw [← recovery]
  refine (pow_le_pow_left₀ (d_nonneg ..) ((d_add_right ..).trans (d_add_right ..)) _).trans ?_
  rw [d_sq,d_sq,norm_add_sq]
  cash [pair_superadd P q Y,pair_comm Y q]

end Margin
end OAI.NumberTheory.RankCircuits.Crystal.Deck
