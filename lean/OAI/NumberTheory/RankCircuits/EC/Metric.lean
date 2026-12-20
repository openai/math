module
public import OAI.NumberTheory.RankCircuits.EC.MetricAt

/-!
# Metric estimates

Slack factor `Geo.slack w` is one at good finite places, at most
`max 2 Cgeo` elsewhere. `mist` automates `delta`/`rho` comparison with slack.
For a good place give `E.slack_good` to `mist`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Geo

variable (E : Geo) (w : World)

lemma quad : Quadratic (E.logN w) := E.quadratic w

@[simp] lemma logN_zero : E.logN w 0 = 0 := (E.quad w).zero
@[simp] lemma logN_neg (P) : E.logN w (-P) = E.logN w P := (E.quad w).neg P

lemma logN_nsmul (n : ℕ) (P) : E.logN w (n • P) = n^2 * E.logN w P := (E.quad w).nsmul ..
lemma logN_tors {P} (hp : IsOfFinAddOrder P) : E.logN w P = 0 := (E.quad w).tors hp
lemma logN_add_tors (P) {Q} (hq : IsOfFinAddOrder Q) : E.logN w (P+Q) = E.logN w P :=
  (E.quad w).add_tors P hq

lemma delta_nonneg (P) : 0 ≤ E.delta w P := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  mist only [E.metric w z]

@[simp] lemma delta_eq_zero (P) : E.delta w P = 0 ↔ P = 0 := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  mist +canonProp only [E.metric w z,E.T.sigma_eq_zero z]

lemma delta_pos {P} (hp : P ≠ 0) : 0 < E.delta w P :=
  lt_of_le_of_ne (E.delta_nonneg ..) (Ne.symm ((E.delta_eq_zero ..).not.mpr hp))

@[simp, mist_rule] lemma delta_zero : E.delta w 0 = 0 := (E.delta_eq_zero ..).mpr rfl

@[simp, mist_rule] lemma delta_neg (P) : E.delta w (-P) = E.delta w P := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  have a := E.metric w (-z); rw [map_neg, logN_neg,Theta.sigma_neg] at a
  mist only [a,E.metric w z]

def StandardAt : World → Prop
  | .inf _ => False
  | @World.fin p _ => E.Good p

open Classical in
def slack : ℝ :=
  if E.StandardAt w then 1 else max 2 (E.Cgeo : ℝ)

open Classical in
lemma slack_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    E.slack (.fin e) = if E.Good p then 1 else max 2 (E.Cgeo : ℝ) := rfl

lemma slack_good {p : Nat.Primes} (e : ℂ ≃+* Cp p) (h : E.Good p) :
    E.slack (.fin e) = 1 := ite_eq_left h

@[simp] lemma slack_inf (g) : E.slack (.inf g) = max 2 (E.Cgeo : ℝ) :=
  ite_eq_right (fun h ↦ h)

@[mist_rule rhs] lemma slack_basic :
    1 ≤ E.slack w ∧ w.loss 2 ≤ E.slack w := by
  cases w with
  | inf => rw [slack_inf]; mist only
  | fin => rw [World.loss_fin,slack]; split <;> mist only

lemma one_le_slack : 1 ≤ E.slack w := (E.slack_basic w).1

lemma slack_max : E.slack w ≤ max 2 (E.Cgeo : ℝ) := by unfold slack; split <;> mist only

lemma Cgeo_ge : (1:ℝ) ≤ E.Cgeo := by exact_mod_cast E.Cgeo_pos

lemma delta_x {P} (hp : P ≠ 0) :
    let z := E.delta w P ^ 2 * max 1 (w.v (E.T.x P))
    z ≤ E.slack w ∧ 1 ≤ E.slack w * z := by
  dsimp only
  by_cases h : E.StandardAt w
  · cases w with
    | inf => exact h.elim
    | fin e => rw [World.v_fin,E.x_exact e P hp (.inl h)]; mist only
  · obtain ⟨l,r⟩ := E.x_metric w P hp
    rw [slack,ite_eq_right h]
    mist only [l,r,E.Cgeo_ge]

@[mist_rule] lemma delta_compare (P) :
    E.delta w P ≤ E.slack w * E.rho w P ∧
    E.rho w P ≤ E.slack w * E.delta w P := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  have pos := E.delta_pos w hp
  cases w with
  | fin e => mist only [pos,E.delta_x (.fin e) hp,E.rho_x (.fin e) hp]
  | inf g =>
    rw [Model.rho_inf,slack_inf]
    mist only [pos,E.arch_upper g P,E.arch_lower g P,E.Cgeo_ge]

lemma delta_le (P) : E.delta w P ≤ E.slack w := by mist only

lemma delta_good {p : Nat.Primes} (e : ℂ ≃+* Cp p) (h : E.Good p) (P) :
    E.delta (.fin e) P = E.rho (.fin e) P := by mist only [E.slack_good e h]

lemma delta_small [Mist.Ultra w.v] {P} (h : E.rho w P < 1) :
    E.delta w P = E.rho w P := by
  cases w with
  | inf g => exact (World.not_ultra g inferInstance).elim
  | fin e =>
    rcases eq_or_ne P 0 with rfl|hp
    · simp
    have x := E.rho_x (.fin e) hp
    have y := E.x_exact e P hp (.inr (by rw [←World.v_fin]; mist only [x,h]))
    rw [←World.v_fin] at y
    mist only [x,y]

lemma chordal {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) :
    E.delta w P ^ 2 * E.delta w Q ^ 2 * w.v (E.T.x P - E.T.x Q) =
    E.delta w (P+Q) * E.delta w (P-Q) := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  obtain ⟨u,rfl⟩ := pr_surjective Q
  have e := congrArg w.v (E.T.add_sigma' hp hq)
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,metric,metric,metric,metric,map_add,map_sub,
    ←neg_sub (E.T.x (pr z))] at e
  mist only [e,E.quadratic w (pr z) (pr u)]

lemma v_psi (z u) : w.v (E.T.psi z u) =
    E.delta w (pr u + pr z) * Real.exp (E.logN w (pr u + pr z)) := by
  rw [Theta.psi,map_mul,World.v_phase,mul_one,metric,map_add]

lemma v_coeff :
    w.v (E.a:ℂ) ≤ E.slack w ∧ w.v (E.b:ℂ) ≤ E.slack w := by
  cases w with
  | fin => mist only
  | inf =>
    rw [slack_inf]
    have h : |(E.a:ℝ)|+|(E.b:ℝ)| ≤ E.Cgeo := by
      simpa using Nat.cast_le (α := ℝ) |>.mpr E.coeff
    mist only [h]

attribute [local mist_rule] World.v_add

lemma delta_xy (P) :
    E.delta w P ^ 2 * w.v (E.T.x P) ≤ E.slack w ∧
    E.delta w P ^ 3 * w.v (E.T.y P) ≤ E.slack w ^ 5 := by
  rcases eq_or_ne P 0 with rfl|hp
  · mist only
  mist only [E.delta_x w hp, congrArg w.v (show _ = _ from E.on hp),E.v_coeff w]

lemma slope_three {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P+Q ≠ 0)
    {r} (p : 0 ≤ r) (a : r ≤ E.delta w P) (b : r ≤ E.delta w Q)
    (c : r ≤ E.delta w (P+Q)) :
    w.v (E.T.slope P Q) * r ≤ E.slack w ^ 2 := by
  have e : E.T.slope P Q ^ 2 = E.T.x (P+Q) + E.T.x P + E.T.x Q := by
    rw [(E.chord hp hq hne).sum]; ring
  mist only [congrArg w.v e,(E.delta_xy w P).1,(E.delta_xy w Q).1,(E.delta_xy w (P+Q)).1,p,a,b,c]

lemma X_bounds (z) :
    let H := Real.exp (2 * E.logN w (pr z))
    let F := max (w.v (E.T.sigma z) ^ 2) (w.v (E.T.X z))
    H ≤ E.slack w * F ∧ F ≤ E.slack w * H := by
  dsimp only
  rw [metric]
  rcases eq_or_ne (pr z) 0 with h|h
  · rw [E.T.X_period h,h,logN_zero]; mist only
  rw [E.T.X_of_ne h,map_mul,map_pow,metric]
  mist only [E.delta_x w h]

lemma Y_bound (z) : w.v (E.T.Y z) ≤ E.slack w ^ 5 * Real.exp (3 * E.logN w (pr z)) := by
  rcases eq_or_ne (pr z) 0 with h|h
  · rw [E.T.Y_period h,h,logN_zero]; mist only [w.v_eps h]
  rw [E.T.Y_of_ne h,map_mul,map_pow,metric]
  mist only [(E.delta_xy w (pr z)).2]

end OAI.NumberTheory.RankCircuits.EC.Geo
