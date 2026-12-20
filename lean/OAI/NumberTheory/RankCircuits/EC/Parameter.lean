module
public import OAI.NumberTheory.RankCircuits.EC.Disk

/-!
# Local parameter and torsion separation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Model

private lemma param_key {a b : ℤ} {x y u v X Y m t : ℂ}
    (h : Chord a x y u v X Y m) (hxy : On a b x y) (ht : t = y-m*x) :
    -(x*v*Y + u*y*Y - X*y*v) = 2*a*m*t - 3*b*m^2 := by
  have dy : y = m*x + t := by rw [ht]; ring
  have dv : v = m*u + t := by linear_combination h.slope - ht
  have dY : Y = -(m*X + t) := by linear_combination h.last + ht
  have prod := h.prod hxy
  have pair := h.pair
  rw [←ht] at prod pair
  rw [dy,dv,dY]
  linear_combination 3*m^2*prod + 2*m*t*pair + t^2*h.sum

private lemma param_bound {a b : ℤ} {x y u v X Y m : ℂ}
    (h : Chord a x y u v X Y m) (hxy : On a b x y)
    (V : AbsoluteValue ℂ ℝ) [Mist.Ultra V] (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1)
    (hx : 1 ≤ r^2 * V x) (hu : 1 ≤ r^2 * V u) (hX : 1 ≤ r^2 * V X)
    (hy : V y ^2 = V x^3) (hv : V v ^2 = V u^3) (hY : V Y ^2 = V X^3) :
    V (x/y + u/v - X/Y) ≤ r^5 := by
  obtain ⟨ny,nv,nY⟩ : y ≠ 0 ∧ v ≠ 0 ∧ Y ≠ 0 := by mist +canonProp only [hx,hu,hX,hy,hv,hY]
  obtain ⟨t,ht⟩ : ∃ t, t = y-m*x := ⟨_,rfl⟩
  rw [show x/y + u/v - X/Y = -(2*a*m*t - 3*b*m^2)/(y*v*Y) by
    rw [←param_key h hxy ht]
    field_simp]
  have prod := h.prod hxy
  rw [←ht] at prod
  obtain ⟨p,q⟩ : V (y*v*Y) = V t^3 ∧ V t^2 = V x*V u*V X := by
    mist only [congrArg V prod,hx,hu,hX,hy,hv,hY,hr,hr0]
  obtain ⟨b1,b2⟩ : V m ≤ r^2 * V t ∧ 1 ≤ r^3 * V t := by
    mist only [congrArg V h.sum,q,hx,hu,hX,hr0]
  mist only [p,b1,b2,hr,hr0]

variable (E : Model) (w : World)

def param (P) := E.T.x P / E.T.y P

@[simp] lemma param_zero : E.param 0 = 0 := by simp [param]
@[simp] lemma param_neg (P) : E.param (-P) = -E.param P := by simp [param,div_neg]

section

variable [Mist.Ultra w.v]

lemma v_param {P} (hp : E.rho w P < 1) : w.v (E.param P) = E.rho w P := by
  rcases eq_or_ne P 0 with rfl|ne
  · simp
  unfold param; mist only [E.rho_x w ne,E.rho_y w ne,hp]

lemma param_add {P Q} {r : ℝ} (hp : E.rho w P ≤ r) (hq : E.rho w Q ≤ r) (hr : r < 1) :
    w.v (E.param P + E.param Q - E.param (P+Q)) ≤ r^5 := by
  have hr0 := (E.rho_nonneg w P).trans hp
  rcases eq_or_ne P 0 with rfl|np
  · simpa using pow_nonneg hr0 5
  rcases eq_or_ne Q 0 with rfl|nq
  · simpa using pow_nonneg hr0 5
  rcases eq_or_ne (P+Q) 0 with e|ne
  · rw [e,eq_neg_of_add_eq_zero_left e]
    simpa using pow_nonneg hr0 5
  have bounds {S} (h : E.rho w S ≤ r) (n : S ≠ 0) :
      1 ≤ r^2 * w.v (E.T.x S) ∧ w.v (E.T.y S)^2 = w.v (E.T.x S)^3 := by
    mist only [E.rho_x w n,E.rho_y w n,h,hr]
  obtain ⟨x,y⟩ := bounds hp np
  obtain ⟨u,v⟩ := bounds hq nq
  obtain ⟨X,Y⟩ := bounds (by mist only [hp,hq]) ne
  exact param_bound (E.chord np nq ne) (E.on np) _ _ hr0 hr x u X y v Y

lemma param_nsmul {P} (hp : E.rho w P < 1) (n : ℕ) :
    w.v (n * E.param P - E.param (n • P)) ≤ E.rho w P ^ 5 := by
  induction n with
  | zero => simpa using pow_nonneg (E.rho_nonneg w P) 5
  | succ n ih =>
    have b := E.param_add w (E.rho_nsmul_le w n P) le_rfl hp
    rw [Nat.cast_succ,succ_nsmul]
    rw [show (n+1)*E.param P - E.param (n • P+P) =
      (n * E.param P - E.param (n • P)) +
        (E.param (n • P) + E.param P - E.param (n • P+P)) by ring]
    exact (Mist.Ultra.na _ _).trans (max_le ih b)

lemma rho_exact {P} (n : ℕ) (h : E.rho w P ^ 4 < w.v (n:ℂ)) :
    E.rho w (n • P) = w.v (n:ℂ) * E.rho w P := by
  have hp : E.rho w P < 1 := by mist only [h]
  mist only [E.v_param w hp,E.v_param w ((E.rho_nsmul_le w n P).trans_lt hp),
    E.param_nsmul w hp n,h]

lemma rho_unit {P} (hp : E.rho w P < 1) {n : ℕ} (hn : w.v (n:ℂ) = 1) :
    E.rho w (n • P) = E.rho w P := by
  rw [E.rho_exact w n (by mist only [hp,hn]),hn,one_mul]

lemma rho_grid_unit {P} {n : ℕ} (hn : w.v (n:ℂ) = 1) (h : P ∈ grid n) (ne : P ≠ 0) :
    E.rho w P = 1 := by
  by_contra b
  mist +canonProp only [E.rho_unit w (by mist only [b]) hn (P := P),ne,mem_grid.mp h]

end

lemma rho_grid {P} {n : ℕ} (hn : 0 < n) (h : P ∈ grid n) (ne : P ≠ 0) :
    1 ≤ n * E.rho w P := by
  cases w with
  | inf g =>
    have : NeZero n := ⟨hn.ne'⟩
    rw [rho_inf]
    exact norm_grid (mem_grid.mpr (by rw [← map_nsmul,mem_grid.mp h,map_zero])) (by simpa)
  | fin e =>
    by_contra b
    have unit := (World.fin e).v_nat_both n hn.ne'
    mist +canonProp only [E.rho_exact (.fin e) n (P := P) (by mist only [unit,b]),mem_grid.mp h,ne,unit]

variable {p : Nat.Primes} (e : ℂ ≃+* Cp p)

lemma rho_exact_deep {P} (hp : E.rho (.fin e) P ^ 4 < (p.val:ℝ)⁻¹) (n : ℕ) :
    E.rho (.fin e) (n • P) = (World.fin e).v (n:ℂ) * E.rho (.fin e) P := by
  have pp := p.prop.one_lt
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    by_cases d : p.val ∣ n
    · obtain ⟨m,rfl⟩ := d
      have lt : m < p.val*m := lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left hn) pp
      rw [mul_smul, rho_exact, ih m lt,Nat.cast_mul,map_mul,mul_assoc]
      mist only [hp]
    · exact E.rho_exact _ _ (by mist only [hp,(World.v_nat_unit e n).mpr d,pp])

lemma rho_tors {P} (ne : P ≠ 0) (ht : IsOfFinAddOrder P) :
    (p.val:ℝ)⁻¹ ≤ E.rho (.fin e) P ^ 4 := by
  by_contra! lt
  have h := E.rho_exact_deep e lt (addOrderOf P)
  rw [addOrderOf_nsmul_eq_zero,rho_zero] at h
  mist only [h,ne,(World.fin e).v_nat_both _ ht.addOrderOf_pos.ne']

end OAI.NumberTheory.RankCircuits.EC.Model
