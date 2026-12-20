module
public import OAI.NumberTheory.RankCircuits.EC.World
public import OAI.NumberTheory.RankCircuits.EC.Model

/-!
# Elliptic disks

An ultrametric in every finite world, from the chord equations.
-/

@[expose] public section
noncomputable section

lemma OAI.NumberTheory.RankCircuits.EC.Theta.x_surj (T : OAI.NumberTheory.RankCircuits.EC.Theta) (x) :
    ∃ P, P ≠ 0 ∧ T.x P = x := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3 + T.A*x + T.B) (by decide : 0 < 2)
  obtain ⟨P,h,hx,-⟩ := T.xy_surj hy
  exact ⟨P,h,hx⟩

namespace OAI.NumberTheory.RankCircuits.EC.Model

variable (E : Model) (w : World)

open Classical in
def rho : World → Pt → ℝ
  | .inf g, P => ‖E.auto g P‖
  | w@(.fin _), P =>
    if P = 0 then 0 else (Real.sqrt (max 1 (w.v (E.T.x P))))⁻¹

lemma rho_inf (g) (P) : E.rho (.inf g) P = ‖E.auto g P‖ := rfl

@[simp, mist_rule] lemma rho_zero : E.rho w 0 = 0 := by cases w <;> simp [rho]

@[simp, mist_rule] lemma rho_neg (P) : E.rho w (-P) = E.rho w P := by
  cases w <;> simp [rho]
  split <;> rename_i h <;> rw [neg_eq_zero] at h <;> simp [h]

lemma rho_sub_swap (P Q) : E.rho w (P-Q) = E.rho w (Q-P) := by rw [←rho_neg,neg_sub]

@[mist_rule rhs] lemma rho_basic (P) :
    0 ≤ E.rho w P ∧ E.rho w P ≤ 1 ∧ (E.rho w P = 0 ↔ P = 0) := by
  cases w with
  | inf g => exact ⟨norm_nonneg _, (Pt.norm_le _).trans (by norm_num), by simp [rho]⟩
  | fin =>
    rw [rho]
    split
    · simp_all
    · rename_i h; mist only [h]

lemma rho_nonneg (P) : 0 ≤ E.rho w P := (E.rho_basic w P).1
lemma rho_le_one (P) : E.rho w P ≤ 1 := (E.rho_basic w P).2.1

@[simp] lemma rho_eq_zero (P) : E.rho w P = 0 ↔ P = 0 := (E.rho_basic w P).2.2
lemma rho_pos {P} (hp : P ≠ 0) : 0 < E.rho w P := by mist only [hp]

section

variable [Mist.Ultra w.v]

lemma rho_x {P} (hp : P ≠ 0) :
    E.rho w P ^ 2 * max 1 (w.v (E.T.x P)) = 1 := by
  cases w with
  | inf g => exact (World.not_ultra g inferInstance).elim
  | fin => rw [rho, ite_eq_right hp]; mist only

lemma rho_y {P} (hp : P ≠ 0) :
    E.rho w P ^ 3 * max 1 (w.v (E.T.y P)) = 1 := by
  mist only [E.rho_x w hp, congrArg w.v (show _ = _ from E.on hp)]

lemma rho_eq_one (P) : E.rho w P = 1 ↔ P ≠ 0 ∧ w.v (E.T.x P) ≤ 1 := by
  by_cases h : P = 0
  · mist only [h]
  · mist only [h,E.rho_x w h]

omit [Mist.Ultra w.v] in
private lemma chord_rule (v : AbsoluteValue ℂ ℝ) [Mist.Ultra v] (A B : ℤ) (a b c m t : ℂ)
    (e1 : c = m^2 - a - b)
    (e2 : a*b+b*c+c*a = A - 2*m*t)
    (e3 : a*b*c = t^2-B) :
    min (v a) (v b) ≤ max 1 (v c) := by
  mist only [congrArg v e1,congrArg v e2,congrArg v e3]

lemma rho_ultra (P Q) : E.rho w (P+Q) ≤ max (E.rho w P) (E.rho w Q) := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  rcases eq_or_ne Q 0 with rfl|hq
  · simp
  rcases eq_or_ne (P+Q) 0 with e|ne
  · mist only [e]
  have c := E.chord hp hq ne
  have b := chord_rule w.v _ _ _ _ _ _ _ c.sum c.pair (c.prod (E.on hp))
  mist only [E.rho_x w hp,E.rho_x w hq,E.rho_x w ne,b]

lemma rho_nsmul_le (n : ℕ) (P) : E.rho w (n • P) ≤ E.rho w P := by
  induction n with
  | zero => simpa using E.rho_nonneg w P
  | succ n ih => rw [succ_nsmul]; exact (E.rho_ultra ..).trans (max_le ih le_rfl)

end

lemma rho_triangle (P Q) : E.rho w (P+Q) ≤ E.rho w P + E.rho w Q := by
  cases w with
  | inf => simp only [rho_inf,map_add]; exact norm_add_le ..
  | fin e => mist only [E.rho_ultra (.fin e) P Q]

lemma rho_add (P Q) : E.rho w (P+Q) ≤ w.loss 2 * max (E.rho w P) (E.rho w Q) := by
  cases w with
  | inf g => rw [World.loss_inf]; mist only [E.rho_triangle (.inf g) P Q]
  | fin => rw [World.loss_fin,one_mul]; exact E.rho_ultra ..

@[mist_rule] lemma rho_nsmul (n : ℕ) (P) :
    E.rho w (n • P) ≤ w.loss n * E.rho w P := by
  cases w with
  | inf => simp only [World.loss_inf, rho_inf, map_nsmul]; exact norm_nsmul_le ..
  | fin => rw [World.loss_fin,one_mul]; exact E.rho_nsmul_le ..

@[mist_rule] lemma rho_add_rules (P Q) :
    E.rho w (P+Q) ≤ w.loss 2 * max (E.rho w P) (E.rho w Q) ∧
    E.rho w P ≤ w.loss 2 * max (E.rho w (P+Q)) (E.rho w Q) ∧
    E.rho w Q ≤ w.loss 2 * max (E.rho w P) (E.rho w (P+Q)) :=
  ⟨E.rho_add .., by simpa using E.rho_add w (P+Q) (-Q), by simpa using E.rho_add w (-P) (P+Q)⟩

@[mist_rule] lemma rho_sub_rules (P Q) :
    E.rho w (P-Q) ≤ w.loss 2 * max (E.rho w P) (E.rho w Q) ∧
    E.rho w P ≤ w.loss 2 * max (E.rho w (P-Q)) (E.rho w Q) ∧
    E.rho w Q ≤ w.loss 2 * max (E.rho w P) (E.rho w (P-Q)) := by
  simpa only [sub_eq_add_neg,rho_neg] using E.rho_add_rules w P (-Q)

variable [Mist.Ultra w.v]

lemma xy_int {P} (hp : E.rho w P = 1) :
    w.v (E.T.x P) ≤ 1 ∧ w.v (E.T.y P) ≤ 1 := by
  obtain ⟨ne,hx⟩ := (E.rho_eq_one ..).mp hp
  mist only [hx,hp,E.rho_y w ne]

lemma slope_exact {P Q} (hp : E.rho w P = 1) (hq : E.rho w Q = 1) (hn : P+Q ≠ 0) :
    max 1 (w.v (E.T.slope P Q)) * E.rho w (P+Q) = 1 := by
  obtain ⟨np,xp⟩ := (E.rho_eq_one ..).mp hp
  obtain ⟨nq,xq⟩ := (E.rho_eq_one ..).mp hq
  mist only [xp,xq,E.rho_x w hn,congrArg w.v (E.chord np nq hn).sum]

lemma xy_dist {P Q} (hp : E.rho w P = 1) (hq : E.rho w Q = 1) :
    w.v (E.T.x P - E.T.x Q) ≤ E.rho w (P-Q) ∧
    w.v (E.T.y P - E.T.y Q) ≤ E.rho w (P-Q) := by
  rcases eq_or_ne P Q with rfl|ne
  · simp
  have hq' : E.rho w (-Q) = 1 := by simpa
  have c := E.chord ((E.rho_eq_one ..).mp hp).1 ((E.rho_eq_one ..).mp hq').1
    (by rw [←sub_eq_add_neg]; exact sub_ne_zero.mpr ne)
  have s := E.slope_exact w hp hq' (by rw [←sub_eq_add_neg]; exact sub_ne_zero.mpr ne)
  rw [Theta.x_neg,Theta.y_neg] at c
  rw [sub_eq_add_neg P, sub_eq_add_neg (E.T.y P)]
  mist only [E.xy_int w hp,E.xy_int w hq,s,congrArg w.v c.slope,congrArg w.v c.dual]

lemma jac {P} (hp : E.rho w P = 1) :
    w.v (discriminant E.a E.b) ≤
      max (w.v (3*E.T.x P^2 + E.a)) (w.v (2*E.T.y P)) ^ 2 := by
  have np : P ≠ 0 := by mist only [hp]
  rw [(E.on np).discriminant_expansion]
  mist only [E.xy_int w hp]

omit [Mist.Ultra w.v] in
private lemma xy_lower_aux (v : AbsoluteValue ℂ ℝ) [Mist.Ultra v] {a : ℤ}
    {x y X Y m} (c : Slope a x y X (-Y) m)
    (hx : v x ≤ 1) (hX : v X ≤ 1) :
    max (v (3*x^2 + a)) (v (2*y)) ≤ max 1 (v m) * max (v (x-X)) (v (y-Y)) := by
  have i1 : 3*x^2 + a = m * (y-Y) + (2*x+X)*(x-X) := by linear_combination -c.dual
  have i2 : 2*y = m*(x-X)+(y-Y) := by linear_combination -c.slope
  rw [i1,i2]
  mist only [hx,hX]

lemma xy_lower {P Q} (hp : E.rho w P = 1) (hq : E.rho w Q = 1) :
    Real.sqrt (w.v (discriminant E.a E.b)) * E.rho w (P-Q) ≤
      max (w.v (E.T.x P - E.T.x Q)) (w.v (E.T.y P - E.T.y Q)) := by
  rw [sub_eq_add_neg P]
  rcases eq_or_ne (P + -Q) 0 with h|h
  · rw [h]; mist only
  have hq' : E.rho w (-Q) = 1 := by simpa
  have c := E.chord ((E.rho_eq_one ..).mp hp).1 ((E.rho_eq_one ..).mp hq').1 h
  rw [Theta.x_neg,Theta.y_neg] at c
  have low := xy_lower_aux w.v c.toSlope (E.xy_int w hp).1 (E.xy_int w hq).1
  mist only [low,E.slope_exact w hp hq' h, E.jac w hp]

end OAI.NumberTheory.RankCircuits.EC.Model
