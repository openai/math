module

public import OAI.NumberTheory.RankCircuits.Assembly.Residual

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology
open Window MeasureTheory

theorem power_exp {X : ℝ} (hx : 1 ≤ X) (n : ℕ) {r : ℝ} (hn : n ≤ r) :
    X^n ≤ exp (r*X) := by
  calc
    _ ≤ exp X ^ n := by gcongr; cash [add_one_le_exp X]
    _ ≤ _ := by rw [← exp_nat_mul]; exact exp_le_exp.mpr (by cash)

theorem jitter_high (X : ℝ) : jitter X ≤ 1 / exp (100*X) := by
  cash [exp_pos (100*X)] unfold [jitter]

private theorem jitter_low {X : ℝ} (hx : 1 ≤ X) : 1 ≤ jitter X * exp (110*X) := by
  have h : 1 ≤ exp (100*X) := one_le_exp (by cash)
  have e := add_one_le_exp (10*X)
  rw [show 110*X = 10*X + 100*X by cash,exp_add]
  cash unfold [jitter]

namespace Scene

variable (S : Scene)

private theorem period_low : 1 ≤ S.P.period * exp (12*S.X) := by
  rw [show 12*S.X = 10*S.X + 2*S.X by cash, exp_add]
  cash [add_one_le_exp (10*S.X),S.big,S.count,S.P.n_real] unfold [Palette.period,width]

private theorem tax_base (N : ℕ) (hN : N ≤ S.X^13) :
    2 * N ≤ jitter S.X * S.P.period * exp (136*S.X) := by
  calc
    _ ≤ exp S.X * exp (13*S.X) := by
      cash [power_exp S.big 13 (r:=13) (by norm_num), S.big,add_one_le_exp S.X]
    _ ≤ (exp S.X * exp (13*S.X)) * ((jitter S.X * exp (110*S.X)) *
          (S.P.period * exp (12*S.X))) := by
      exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (jitter_low S.big) S.period_low)
    _ = _ := by
      rw [show 136*S.X = (S.X+13*S.X)+(110*S.X+12*S.X) by cash,exp_add,exp_add,exp_add]
      cash

theorem tax (d : Recipe) (hj : d.η = jitter S.X) (hN : d.N ≤ S.X^13)
    (q : Strip) (hq : q.ℓ ≤ S.P.period) :
    q.ℓ * q.taxLog d ≤ S.P.period * (137*S.X) := by
  have hp := q.pos
  have hw := S.P.period_pos
  have he := exp_pos (136*S.X)
  have h : q.taxLog d ≤ 136*S.X + log (S.P.period/q.ℓ) := by
    apply exp_le_exp.mp
    rw [exp_add,exp_log (by cash), Strip.taxLog,exp_log (by cash [d.casts,d.jitter])]
    rw [div_le_iff₀ (by cash [d.jitter])]
    have h := S.tax_base _ hN
    rw [← hj] at h
    exact h.trans (le_of_eq (by field_simp))
  cash [log_le_sub_one_of_pos (show 0 < S.P.period/q.ℓ by cash),S.big]

def target (d : Recipe) := if d.rank then 20 else exp (100*S.X)

theorem target_lb (d : Recipe) : 1 ≤ S.target d := by
  unfold target
  split
  · norm_num
  · exact one_le_exp (by cash [S.big])

structure Regime (d : Recipe) : Prop where
  hj : d.η = jitter S.X
  rounds : d.N ≤ S.X^13
  rank : d.rank = true → S.X^12 ≤ d.N ∧ ∀ a, 2*S.X^4 ≤ S.P.c a

namespace Regime
variable {S : Scene} {d : Recipe} (g : Regime S d)
include g

theorem budget_pace : S.X^12 ≤ d.N * S.target d := by
  unfold target
  split
  next h => cash [(g.rank h).1]
  · cash [power_exp S.big 12 (r:=100) (by norm_num),exp_pos (100*S.X), d.casts]

private theorem tail (q : Strip) (a : ℝ) (hC : S.P.c a ≤ q.C) :
    q.tail ≤ S.target d / S.X^8 := by
  have hx := S.big
  have hq := q.clip
  unfold Strip.tail target
  split
  next he =>
    have h : S.X^8 ≤ (1+q.C)^2 := by cash [(g.rank he).2 a]
    cash
  · refine le_trans (b := 1) ?_ ?_
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by cash))
    · cash [power_exp S.big 8 (r:=100) (by norm_num)]

private theorem fee : d.fee ≤ S.target d ^ 2 / exp (100*S.X) := by
  have hx := S.big
  have he : 1 ≤ exp (100*S.X) := one_le_exp (by cash)
  unfold Recipe.fee target
  split
  · rw [g.hj]
    cash [jitter_high S.X,jitter_pos S.X]
  · cash

private theorem coeff (q : Strip) (hb : q.b ≤ bank S.X * 2) (a) (hc : S.P.c a ≤ q.C) :
    q.b * (q.b/d.N + q.tail + √d.η) ≤ 10^12 * (S.target d / S.X^4) := by
  have hx := S.big
  have ht := S.target_lb d
  have hη : √d.η ≤ S.target d / S.X^8 := by
    rw [g.hj]
    refine le_trans (b := 1/S.X^8) ?_ (by cash)
    rw [sqrt_le_iff]
    refine ⟨by cash,(jitter_high _).trans ?_⟩
    rw [div_pow,one_pow,←pow_mul]
    exact one_div_le_one_div_of_le (by cash) (power_exp hx _ (by norm_num))
  have hN : q.b/d.N ≤ 2 * 10^5 * (S.target d / S.X^8) := by
    have hb' : q.b ≤ 2 * 10^5 * S.X^4 := by cash unfold [bank]
    have h := d.casts
    field_simp
    cash [g.budget_pace]

  calc
    _ ≤ (bank S.X * 2) * (3 * 10^5 * (S.target d / S.X^8)) := by
      exact mul_le_mul_of_nonneg_left (by cash [g.tail q a hc]) (by cash [q.bank_one]) |>.trans
        (mul_le_mul_of_nonneg_right hb (by cash))
    _ ≤ _ := by
      unfold bank
      field_simp
      cash

private theorem unit (q : Strip) (hl : q.ℓ ≤ S.P.period) (hb : q.b ≤ bank S.X * 2)
    (m : ℝ) (hm : q.m ≤ m * 2) (a) (hc : S.P.c a ≤ q.C) :
    q.cost d ≤
      S.P.period * (10^14 * d.N * S.X^9 * m^2 + 2 * 10^12 * (S.target d / S.X^4) * m)
        + S.target d ^ 2 / exp (100*S.X) := by
  rw [Strip.cost,mul_add S.P.period]
  have hp := S.P.period_pos
  have hx := S.big
  have ht := S.target_lb d
  have hq := q.weight
  have bm := q.bank_one
  apply add_le_add _ g.fee
  apply add_le_add
  · suffices q.diag d ≤ S.P.period * (10^14 * S.X^9 * m^2) by
      linear_combination (d.N : ℝ) * this
    calc
      _ = (q.b*q.m)^2 * (q.ℓ * q.taxLog d) := by rw [Strip.diag]; ring
      _ ≤ (q.b*q.m)^2 * (S.P.period * (137*S.X)) := by
        exact mul_le_mul_of_nonneg_left (S.tax d g.hj g.rounds q hl) (sq_nonneg _)
      _ ≤ ((bank S.X * 2)*(m*2))^2 * (S.P.period * (137*S.X)) := by
        have pb := bank_nonneg S.X
        have h : 0 ≤ q.b := by cash
        have h₁ : 0 ≤ S.X := by cash
        gcongr
      _ ≤ _ := by cash [S.P.period * (S.X^9*m^2)] unfold [bank]
  · rw [Strip.lin,mul_assoc (q.ℓ*q.m)]
    calc
      _ ≤ (q.ℓ*q.m) * (10^12 * (S.target d / S.X^4)) :=
          mul_le_mul_of_nonneg_left (g.coeff q hb a hc) (by cash [q.pos])
      _ ≤ (S.P.period*(m*2)) * (10^12 * (S.target d / S.X^4)) :=
          mul_le_mul_of_nonneg_right (by cash) (by cash)
      _ = _ := by ring

theorem cell (C : Cell) (t m) (hm : C.m ≤ m) :
    ∑ u, (C.strip S t u).cost d ≤
      (10^14 * d.N * S.X^9 * m^2 + 2 * 10^12 * (S.target d / S.X^4) * m)
        + exp (3*S.X) * (S.target d ^ 2 / exp (100*S.X)) := by
  refine (Finset.sum_le_sum (fun u _ => g.unit (C.strip S t u)
    (C.strip_short ..) (C.strip_bank ..) m (le_trans (C.strip_amp ..) (by cash))
    C.a.2 (C.strip_C ..))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_add]
  have hn : Fintype.card (C.Tiles S) ≤ S.P.n + 1 := Tile.card
  have hx := S.big
  apply add_le_add
  · rw [← mul_assoc]
    have hm' : 0 ≤ m := by cash [C.pos]
    have ht : 0 ≤ S.target d := by cash [S.target_lb d]
    have hx' : 0 < S.X := by cash
    exact mul_le_of_le_one_left (by positivity)
      (by cash [Tile.nper S.P,S.P.period_le,S.P.period_pos] unfold [width])
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show 3*S.X = S.X + 2*S.X by cash,exp_add]
    cash [add_one_le_exp S.X,S.count,S.P.n_real]

end Regime
end Scene

namespace Picture

variable {I : Type} [Fintype I] {A : Set Nat.Primes} (P : Picture I A)

private theorem fee_count (hu : P.U ≤ P.S.X ^ 27) :
    Fintype.card I * (exp (3*P.S.X) * (P.M ^ 2 / exp (100*P.S.X))) ≤ P.M ^ 2 / P.S.X^4 := by
  have hx := P.S.big
  have hn : Fintype.card I ≤ exp (28*P.S.X) := by
    rw [show 28*P.S.X = 27*P.S.X + P.S.X by cash,exp_add]
    cash [P.count,power_exp hx 27 (r:=27) (by norm_num),add_one_le_exp P.S.X,
      one_le_pow₀ (n:=27) hx]
  have he : (Fintype.card I * exp (3*P.S.X)) * P.S.X^4 ≤ exp (100*P.S.X) := by
    rw [show 100*P.S.X = (28*P.S.X+3*P.S.X) + 69*P.S.X by cash,exp_add,exp_add]
    gcongr; exact power_exp hx _ (by norm_num)
  rw [← mul_assoc]
  cash [exp_pos (100*P.S.X), (Fintype.card I * exp (3*P.S.X)) * P.M^2]

def reserve : ℝ := P.d.N * P.S.X^9 * P.Q + P.M^2 / P.S.X^4

theorem reserve_terms :
    0 ≤ P.reserve ∧ P.d.N * P.S.X^9 * P.Q ≤ P.reserve ∧
      P.M^2 / P.S.X^4 ≤ P.reserve := by
  unfold reserve
  refine ⟨?_,?_,?_⟩ <;> cash [P.S.big,P.Q_nonneg]

theorem cost_le (g : P.S.Regime P.d) (hu : P.U ≤ P.S.X ^ 27)
    (hm : P.M = P.S.target P.d) :
    P.plan.cost ≤ 10^15 * P.reserve := by
  change ∑ j, (P.plan.slot j).cost P.d ≤ _
  rw [P.sum_slot (fun q => q.cost P.d)]
  have he (C : Cell) : (C.echo P.e).m ≤ C.m :=
    mul_le_of_le_one_right C.pos.le (exp_le_one_iff.mpr (by cash [P.e.large,logp_pos P.e.p]))
  refine (Finset.sum_le_sum fun i _ => add_le_add
    (g.cell _ _ _ le_rfl) (g.cell _ _ _ (he _))).trans ?_
  simp only [← hm, Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  cash [P.fee_count hu,P.reserve_terms] unfold [M,Q]
