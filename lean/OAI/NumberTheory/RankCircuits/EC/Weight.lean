module
public import OAI.NumberTheory.RankCircuits.EC.Metric
public import OAI.NumberTheory.RankCircuits.EC.Factor

/-!
# Metric on sections

Normalize a value by dividing its absolute value by the weight of the
fiber. Weight is quadratic/linear, and trivial on torsion arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Geo

variable (E : Geo) (w : World)

def polarN (P) := (E.quad w).diff P

lemma polarN_def (P Q) :
    E.polarN w P Q = E.logN w (P+Q) - E.logN w P - E.logN w Q := rfl

lemma polarN_swap (P Q) : E.polarN w P Q = E.polarN w Q P := (E.quad w).symm P Q

lemma polarN_tors {P} (hp : IsOfFinAddOrder P) (Q) : E.polarN w P Q = 0 := by
  rw [polarN_swap,polarN_def,E.logN_add_tors w Q hp,E.logN_tors w hp]; ring

def weight (d : ℤ) (z x : Z) := Real.exp (d * E.logN w (pr x) + E.polarN w (pr x) (pr z))

@[mist_rule rhs] lemma weight_pos (d z x) : 0 < E.weight w d z x := Real.exp_pos _

lemma weight_add (d e z t x) :
    E.weight w (d+e) (z+t) x = E.weight w d z x * E.weight w e t x := by
  simp only [weight,Int.cast_add,map_add,←Real.exp_add]; congr 1; ring

lemma weight_zero (d x) : E.weight w d 0 x = Real.exp (d * E.logN w (pr x)) := by simp [weight]

@[simp, mist_rule] lemma weight_zero_zero (x) : E.weight w 0 0 x = 1 := by simp [weight_zero]

lemma weight_tors (d z) {x} (hx : IsOfFinAddOrder (pr x)) : E.weight w d z x = 1 := by
  simp [weight,E.polarN_tors w hx,E.logN_tors w hx]

@[simp, mist_rule] lemma weight_at_zero (d z) : E.weight w d z 0 = 1 := E.weight_tors w d z (by simp)

lemma weight_sub (d e z t x) :
    E.weight w (d-e) (z-t) x = E.weight w d z x / E.weight w e t x := by
  rw [eq_div_iff (E.weight_pos ..).ne',←weight_add,sub_add_cancel,sub_add_cancel]

lemma weight_relabel {z t} (h : pr z = pr t) (d x) :
    E.weight w d z x = E.weight w d t x := by rw [weight,weight,h]

lemma weight_translate (d z x y) :
    E.weight w d z (x+y) = E.weight w d (z+d • y) x * E.weight w d z y := by
  simp only [weight,map_add,map_zsmul,zsmul_eq_mul,←Real.exp_add]
  rw [polarN_swap,map_add,←E.polarN_swap w (pr x),←E.polarN_swap w (pr y),
    E.polarN_def w (pr x) (pr y)]
  congr 1; ring

lemma weight_pull (m : ℤ) (d z x) :
    E.weight w d z (m • x) = E.weight w (m^2*d) (m • z) x := by
  simp only [weight,map_zsmul,(E.quad w).zsmul]
  rw [polarN_swap,map_zsmul,polarN_swap]; push_cast; ring_nf

lemma weight_pow (n : ℕ) (d z x) :
    E.weight w (n*d) (n • z) x = E.weight w d z x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,←ih,←weight_add,succ_nsmul,Nat.cast_succ,add_mul,one_mul]

lemma cost_psi (z x) :
    w.v (E.T.psi z x) / E.weight w 1 z x =
    Real.exp (E.logN w (pr z)) * E.delta w (pr x + pr z) := by
  rw [E.v_psi,weight,polarN_def,Int.cast_one]; mist only

lemma cost_psi_ratio {z} (nz : pr z ≠ 0) (x) :
    w.v (E.T.psi z x / E.T.sigma z) / E.weight w 1 z x =
    E.delta w (pr x + pr z) / E.delta w (pr z) := by
  mist only [E.cost_psi w z x,E.metric w z,E.delta_pos w nz]

lemma weight_prod_psi {n} (a : Fin n → Z) (x) :
    E.weight w n (∑ i, a i) x = ∏ i, E.weight w 1 (a i) x := by
  simp [weight,map_sum, ←Real.exp_sum, Finset.sum_add_distrib]

lemma cost_factor {d z f} (hf : E.T.Sec d z f) (ne : f ≠ 0) :
    ∃ (n : ℕ) (P : Fin n → Pt) (c : ℝ), d = n ∧ 0 < c ∧
      ∀ x, w.v (f x) / E.weight w d z x = c * ∏ i, E.delta w (pr x - P i) := by
  obtain ⟨n,a,l,c,rfl,h,rfl,hc,e⟩ := hf.factor ne
  refine ⟨n, fun i ↦ -pr (a i), w.v c * ∏ i, Real.exp (E.logN w (pr (a i))), rfl,
    mul_pos (w.v.pos hc) (Finset.prod_pos fun _ _ ↦ Real.exp_pos _),fun x ↦ ?_⟩
  rw [E.weight_relabel w (show pr (l + ∑ i, a i) = pr (∑ i, a i) by rw [map_add,h,zero_add]),
    weight_prod_psi,e,map_mul,map_mul,map_pow,World.v_phase,one_pow,mul_one,map_prod,
    mul_div_assoc,←Finset.prod_div_distrib]
  simp only [cost_psi,Finset.prod_mul_distrib,sub_neg_eq_add,mul_assoc]

lemma cost_zero (d z x) (v : ℂ) :
    w.v v / E.weight w d z x = 0 ↔ v = 0 := by mist +canonProp only

lemma cost_bound_factor {d z f} (hf : E.T.Sec d z f) :
    ∃ (P : Fin d.toNat → Pt) (c : ℝ), 0 ≤ c ∧
      ∀ x, w.v (f x) / E.weight w d z x = c * ∏ i, E.delta w (pr x - P i) := by
  by_cases ne : f = 0
  · exact ⟨0,0,le_rfl,by simp [ne]⟩
  · obtain ⟨n,P,c,rfl,h,e⟩ := E.cost_factor w hf ne
    rw [Int.toNat_natCast]
    exact ⟨P,c,h.le,e⟩

end OAI.NumberTheory.RankCircuits.EC.Geo
