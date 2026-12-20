module

public import OAI.NumberTheory.RankCircuits.Assembly.Mixed
public import OAI.NumberTheory.RankCircuits.Assembly.Price
public import OAI.NumberTheory.RankCircuits.Assembly.Limits

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology

open St Arena

namespace Strip

variable (q : Strip) (d : Recipe)

lemma store_s : 1 / √q.s ≤ q.store :=
  div_le_div_of_nonneg_right q.bank_one (sqrt_nonneg _)

lemma replay_loss {K : ℝ} (hK : 1 ≤ K) :
    2*((2*K*√d.η*q.store) * (2/√q.s) + q.store * (K*d.η/√q.s)) ≤
      10*K*q.loss d := by
  have a := q.store_pos
  have i : d.η ≤ √d.η := by cash [d.jitter,d.small]
  have c := q.blemish_pos
  have b := q.vol_pos
  have h : 0 < K := by cash
  calc
    _ ≤ 10*K*(q.store * (√d.η/√q.s)) := by
      linear_combination (2*q.store*K/√q.s)*i
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      cash [q.loss_floor d,q.store * (q.blemish/q.vol)]

variable {g : Scale} {A : Arena g} {V : A.Obj}
variable {K : ℝ} {ε k : g.R}
variable (hK : 1 ≤ K) (he : 0 < ε) (hk : 0 ≤ k) (ks : Capped (k/ε) q.store)

include hK he hk ks

private lemma root {x : g.R} (hx : 0 ≤ x) (m : Capped (x/ε) (K*d.η/√q.s)) :
    Capped ((2*k*x).sqrt/ε) (2*K*√d.η*q.store) := by
  have s := q.store_pos
  have j := d.jitter
  have h : 0 < K := by cash
  apply Capped.root (by cash)
  refine (ks.twice.both m).settle ?_ ?_
  · refine .of_le (le_of_eq ?_)
    rw [div_pow,(Scale.R.sqrt_props _).2]
    rw [max_eq_left (by cash)]; ring
  calc
    _ ≤ 2*q.store*(2*K*K*d.η*q.store) := by
      rw [div_eq_mul_one_div]
      gcongr
      · cash
      · exact q.store_s
    _ = _ := by linear_combination -(2*K*q.store)^2 * sq_sqrt j.le

lemma reserve (X Y T X' Y' T' F R : V.Pt)
    (y : Capped (Y.d₁ Y'/ε) (K*d.η/√q.s))
    (t : Capped (T.d₁ T'/ε) (K*d.η/√q.s))
    (step : Capped (X'.d T'/ε) (2/√q.s))
    (f : F ≤ R.shift k) (r : R ≤ F.shift k)
    (near : R.d Y' ≺ ε)
    (xy : Y.d X = Y'.d X') (ty : Y.d T = Y'.d T') :
    Capped ((((Y.grab F k).d T ^ 2 - Y.d X ^ 2) -
      (F.d T' ^ 2 - (F.grab Y k).d X' ^ 2))/ε^2)
      (10*K*q.loss d) := by
  have a : Capped ((F.grab Y k).d Y'/ε) (2*K*√d.η*q.store) := by
    apply (q.root d hK he hk ks (by cash) y).down
    have p := div_le_div_of_nonneg_right (grab_rest Y Y' F R hk f r) he.le
    rw [add_div] at p
    trop
  refine ((a.both step).add (ks.both t)).twice.settle (.of_le ?_) (q.replay_loss d hK)
  have l := replay_sq X Y T X' Y' T' F hk
  dsimp at l
  rw [xy,ty] at l
  rw [xy]
  linear_combination (1/ε^2)*l
