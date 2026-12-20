module
public import OAI.NumberTheory.RankCircuits.EC.Job
public import OAI.NumberTheory.RankCircuits.EC.Metric
public import OAI.NumberTheory.RankCircuits.EC.Parameter
public import OAI.NumberTheory.RankCircuits.EC.Relief

/-!
# Grid prices

All torsion here has order dividing `fullN`. Small denominators
are bounded at all bad places, and are units at the rest.
One coin = exp(k³) at bad or arch, else 1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E) (w : World)

lemma d_exp : (J.d:ℝ) ≤ Real.exp ((J.k:ℝ)^2) := by
  rw [d,Nat.cast_pow,sq,Real.exp_nat_mul]
  gcongr
  mist only [J.ell_le_k,Real.add_one_le_exp J.k]

lemma full_exp : (J.fullN:ℝ) ≤ Real.exp ((J.k:ℝ)^3) := by
  rw [fullN]
  push_cast
  mist only [J.d_exp,J.d_large,J.k_large,(J.k:ℝ)^3 - 33*(J.k:ℝ)^2]

lemma clean_unit {p : Nat.Primes} (e : ℂ ≃+* Cp p) (hp : p ∉ E.bad) :
    (World.fin e).v (J.fullN:ℂ) = 1 :=
  (World.v_nat_unit ..).mpr (p.prop.coprime_iff_not_dvd.mp (J.full_coprime hp))

def coin : ℝ := E.allow w ((J.k:ℝ)^3)

lemma coin_pow : J.coin w ^ 100 ≤ E.allow w ((J.k:ℝ)^4) := by
  mist only [J.k_large,(J.k:ℝ)^4-100*(J.k:ℝ)^3] unfold [coin]

lemma one_le_coin : 1 ≤ J.coin w := by mist only [] unfold [coin]

lemma coin_big (h : E.relief w = 1) : (J.fullN:ℝ) ≤ J.coin w := by
  mist only [J.full_exp,h] unfold [coin]

lemma d_le_full : J.d ≤ J.fullN :=
  Nat.le_of_dvd (NeZero.pos _) (J.d_dvd.trans J.main_dvd)

lemma slack_le : E.slack w ≤ J.coin w := by
  by_cases h : E.relief w = 1
  · mist only [J.coin_big w h,E.slack_max w,E.Cgeo_le_C,J.large,J.k_large,J.k_lt_d,J.d_le_full]
  · cases w with
    | inf => exact (h rfl).elim
    | @fin p e =>
      rw [E.relief_fin] at h
      have clean : p ∉ E.bad := mt (fun hb ↦ ite_eq_left hb) h
      rw [E.slack_good _ (E.clean_good p clean)]
      exact J.one_le_coin _

lemma loss_full : w.loss J.fullN ≤ J.coin w :=
  E.loss_le_allow w (by positivity) J.full_exp

lemma loss_d : w.loss J.d ≤ J.coin w := by
  mist only [J.d_le_full,J.loss_full w]

@[mist_rule rhs] lemma coin_slack :
    E.slack w ≤ J.coin w ∧ 1 ≤ J.coin w :=
  ⟨J.slack_le w, J.one_le_coin w⟩

lemma two_v_full :
    w.v (J.fullN:ℂ) ≤ J.coin w ∧ 1 ≤ w.v (J.fullN:ℂ) * J.coin w := by
  by_cases h : E.relief w = 1
  · mist only [w.v_nat_both _ (NeZero.ne J.fullN),J.coin_big w h]
  · cases w with
    | inf => exact (h rfl).elim
    | @fin p e =>
      have clean : p ∉ E.bad := by mist +canonProp only [h]
      rw [J.clean_unit _ clean]; mist only

variable {P Q : Pt}

lemma rho_grid (hp : P ∈ grid J.fullN) (hne : P ≠ 0) : 1 ≤ E.rho w P * J.coin w := by
  by_cases h : E.relief w = 1
  · mist only [E.rho_grid w (NeZero.pos _) hp hne,J.coin_big w h]
  · cases w with
    | inf => exact (h rfl).elim
    | @fin p e =>
      have clean : p ∉ E.bad := by mist +canonProp only [h]
      rw [E.rho_grid_unit _ (J.clean_unit _ clean) hp hne]
      mist only

lemma delta_grid (hp : P ∈ grid J.fullN) (hne : P ≠ 0) :
    1 ≤ E.delta w P * J.coin w ^ 2 := by mist only [J.rho_grid w hp hne]

lemma slope_grid (hp : P ∈ grid J.fullN) (hq : Q ∈ grid J.fullN) :
    w.v (E.T.slope P Q) ≤ J.coin w ^ 4 := by
  rcases eq_or_ne P 0 with rfl|np
  · rw [Theta.slope_zero_left]; mist only
  rcases eq_or_ne Q 0 with rfl|nq
  · rw [Theta.slope_zero]; mist only
  rcases eq_or_ne (P+Q) 0 with e|ne

  · rw [E.T.slope_of_sum e]; mist only
  have low {R} (hr : R ∈ grid J.fullN) (nr : R ≠ 0) :
      (J.coin w ^ 2)⁻¹ ≤ E.delta w R := by mist only [J.delta_grid w hr nr]
  mist only [E.slope_three w np nq ne (by positivity)
    (low hp np) (low hq nq) (low ((grid _).add_mem hp hq) ne)]

lemma zeta_grid (hp : P ∈ grid J.fullN) : w.v (E.T.zeta P) ≤ J.coin w ^ 6 := by
  have e (n : ℕ) :
      ∑ i ∈ Finset.range n, E.T.slope (i • P) P = E.T.zeta (n • P) - n*E.T.zeta P := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,Nat.cast_succ,succ_nsmul,Theta.slope]; ring
  have bound := w.v_sum (Finset.range J.fullN) (fun i ↦ E.T.slope (i • P) P)
    (by positivity) (fun i _ ↦ J.slope_grid w ((grid _).nsmul_mem hp i) hp)
  rw [e,mem_grid.mp hp,Theta.zeta_zero,Finset.card_range,zero_sub] at bound
  mist only [bound,J.loss_full w,J.two_v_full w]

lemma xy_grid (hp : P ∈ grid J.fullN) :
    w.v (E.T.x P) ≤ J.coin w ^ 5 ∧ w.v (E.T.y P) ≤ J.coin w ^ 11 := by
  rcases eq_or_ne P 0 with rfl|ne
  · rw [Theta.x_zero,Theta.y_zero]; mist only
  mist only [E.delta_xy w P,J.delta_grid w hp ne]

lemma psi_grid {z u} (hp : pr u + pr z ∈ grid J.fullN) :
    w.v (E.T.psi z u) ≤ J.coin w := by
  rw [E.v_psi,E.logN_tors w (torsion_of_grid hp)]
  mist only

lemma psi_lower {z u} (hp : pr u + pr z ∈ grid J.fullN) (ne : pr u + pr z ≠ 0) :
    1 ≤ w.v (E.T.psi z u) * J.coin w ^ 2 := by
  rw [E.v_psi,E.logN_tors w (torsion_of_grid hp)]
  simpa using J.delta_grid w hp ne

lemma zeta_clear (hp : P ∈ grid J.fullN) :
    E.Clear ((J.k:ℝ)^4) (E.T.zeta P) :=
  fun w ↦ by mist only [J.zeta_grid w hp,J.coin_pow w]

lemma psi_clear {z u} (hp : pr u + pr z ∈ grid J.fullN) :
    E.Clear ((J.k:ℝ)^4) (E.T.psi z u) :=
  fun w ↦ by mist only [J.psi_grid w hp,J.coin_pow w]

lemma psi_twoWay {z u} (hp : pr u + pr z ∈ grid J.fullN) (ne : pr u + pr z ≠ 0) :
    E.TwoWay ((J.k:ℝ)^4) (E.T.psi z u) :=
  ⟨(E.T.psi_eq_zero ..).not.mpr ne,J.psi_clear hp,
   fun w ↦ by mist only [J.psi_lower w hp ne,J.coin_pow w]⟩

lemma sigma_twoWay {z} (hp : pr z ∈ grid J.fullN) (ne : pr z ≠ 0) :
    E.TwoWay ((J.k:ℝ)^4) (E.T.sigma z) := by
  simpa using J.psi_twoWay (u := z) (z := 0) (by simpa) (by simpa)

end OAI.NumberTheory.RankCircuits.EC.Job
