module
public import OAI.NumberTheory.RankCircuits.EC.Factor

/-!
# Archimedean coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Theta

open PeriodPair OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (T : Theta)

def pair := scalePair (stdPair T.tau) T.s T.sne

lemma scale : LatticeScale (stdPair T.tau) T.pair T.s := scalePair_scale ..

def A := -T.pair.g₂ / 4
def B := -T.pair.g₃ / 4

lemma chart_lat (u) : T.chart u ∈ T.pair.lattice ↔ pr u = 0 := by
  rw [chart_def,T.scale.mem,coord_lat]

lemma chart_off {u} (hu : pr u ≠ 0) : T.chart u ∉ T.pair.lattice :=
  (T.chart_lat u).not.mpr hu

private lemma coord_congr (u) : T.coord (pr u).up - T.coord u ∈ lat T.tau := by
  rw [←map_sub,T.coord_lat,map_sub,pr_up,sub_self]

lemma x_coord (u) : T.x (pr u) = ℘[stdPair T.tau] (T.coord u) / T.s ^ 2 := by
  rw [x,X_eq (T.coord_congr u)]

lemma y_coord (u) : T.y (pr u) = ℘'[stdPair T.tau] (T.coord u) / (2 * T.s ^ 3) := by
  rw [y,Y_eq (T.coord_congr u)]

lemma x_chart (u) : T.x (pr u) = ℘[T.pair] (T.chart u) := by
  rw [x_coord,chart_def,T.scale.X]

lemma y_chart (u) : T.y (pr u) = ℘'[T.pair] (T.chart u) / 2 := by
  rw [y_coord,chart_def,T.scale.Y]; ring

@[simp] lemma x_zero : T.x 0 = 0 := by simp [x]
@[simp] lemma y_zero : T.y 0 = 0 := by simp [y]

@[simp] lemma x_neg (P) : T.x (-P) = T.x P := by
  obtain ⟨u,rfl⟩ := pr_surjective P
  rw [← map_neg,x_chart,x_chart,map_neg,weierstrassP_neg]

@[simp] lemma y_neg (P) : T.y (-P) = -T.y P := by
  obtain ⟨u,rfl⟩ := pr_surjective P
  rw [← map_neg,y_chart,y_chart,map_neg,derivWeierstrassP_neg,neg_div]

lemma y_sq {P} (hP : P ≠ 0) : T.y P ^ 2 = T.x P ^ 3 + T.A * T.x P + T.B := by
  obtain ⟨u,rfl⟩ := pr_surjective P
  rw [y_chart,x_chart,div_pow,derivWeierstrassP_sq _ _ (T.chart_off hP),A,B]
  ring

lemma x_eq_iff {P Q} (hP : P ≠ 0) (hQ : Q ≠ 0) : T.x P = T.x Q ↔ P = Q ∨ P = -Q := by
  obtain ⟨u,rfl⟩ := pr_surjective P
  obtain ⟨v,rfl⟩ := pr_surjective Q
  rw [x_chart,x_chart,X_eq_iff (T.chart_off hP) (T.chart_off hQ),
    ←map_sub,←map_add,chart_lat,chart_lat,map_sub,map_add,sub_eq_zero,eq_neg_iff_add_eq_zero]

lemma y_eq_zero (P) : T.y P = 0 ↔ P + P = 0 := by
  obtain ⟨u,rfl⟩ := pr_surjective P
  rw [y_chart,div_eq_zero_iff,Y_zero,two_mul,←map_add,chart_lat,map_add,
    or_iff_left two_ne_zero]

lemma xy_inj {P Q} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : T.x P = T.x Q) (hy : T.y P = T.y Q) : P = Q := by
  rcases (T.x_eq_iff hP hQ).mp hx with h|rfl
  · exact h
  rw [y_neg] at hy
  rw [neg_eq_iff_add_eq_zero, ←T.y_eq_zero]
  linear_combination -hy / 2

lemma xy_surj {x y} (h : y^2 = x^3 + T.A*x + T.B) :
    ∃ P, P ≠ 0 ∧ T.x P = x ∧ T.y P = y := by
  have e : (2*y)^2 = 4*x^3 - T.pair.g₂*x - T.pair.g₃ := by rw [mul_pow,h,A,B]; ring
  obtain ⟨z,hz,hx,hy⟩ := cubic_surj T.pair e
  obtain ⟨u,rfl⟩ := T.chart.surjective z
  exact ⟨pr u,(T.chart_lat u).not.mp hz,(T.x_chart u).trans hx,by rw [y_chart,hy]; ring⟩

lemma deriv_x {u} (hu : pr u ≠ 0) :
    HasDerivAt (fun t ↦ T.x (pr (u + T.chart.symm t))) (2*T.y (pr u)) 0 := by
  simp only [x_chart,y_chart,map_add T.chart,T.chart.apply_symm_apply]
  rw [mul_div_cancel₀ _ two_ne_zero]
  simpa [Function.comp_def] using! (deriv_X (T.chart_off hu)).comp_of_eq 0
    ((hasDerivAt_id' _).const_add (T.chart u)) (add_zero _).symm

lemma deriv_y {u} (hu : pr u ≠ 0) :
    HasDerivAt (fun t ↦ T.y (pr (u + T.chart.symm t))) (3*T.x (pr u)^2+T.A) 0 := by
  simp only [x_chart,y_chart,map_add T.chart,T.chart.apply_symm_apply]
  convert! ((deriv_Y (T.chart_off hu)).comp_of_eq 0
    ((hasDerivAt_id' _).const_add (T.chart u)) (add_zero _).symm).div_const 2 using 1
  unfold A; ring

@[simp] lemma zeta_zero : T.zeta 0 = 0 := by simp [zeta,L,theta_zero]

private lemma diff_sigma_aux {u} (hu : pr u ≠ 0) :
    T.diff 1 0 T.sigma u = T.sigma u *
      ((L T.tau (T.coord u) + 2 * Real.pi * Complex.I * Z.v u) / T.s) := by
  have h₁ := ((deriv_theta ((T.coord_lat _).not.mpr hu)).comp_of_eq 0
    (((hasDerivAt_id' 0).div_const T.s).const_add (T.coord u)) (by simp))
  have h₂ := ((((hasDerivAt_id' 0).div_const T.s).const_mul
    (2 * Real.pi * Complex.I * Z.v u)).cexp)
  have h := (((h₁.const_mul T.s).mul_const (T.q u u)).mul h₂).deriv
  simp only [Function.comp_def] at h
  rw [diff,trace_sigma,sigma]
  refine h.trans ?_
  simp; ring

lemma diff_sigma {u} (hu : pr u ≠ 0) :
    T.diff 1 0 T.sigma u = T.sigma u * T.zeta (pr u) := by
  let e := (pr_up (pr u)).symm
  rw [(diff_period (T := T) T.sec_sigma.per 0).congr e, T.diff_sigma_aux (by simpa),
    T.sec_sigma.per.congr e, ←mul_assoc,zeta]

lemma zeta_coord {u} (hu : pr u ≠ 0) :
    T.zeta (pr u) = (L T.tau (T.coord u) + 2 * Real.pi * Complex.I * Z.v u) / T.s :=
  mul_left_cancel₀ (show T.sigma u ≠ 0 by simpa)
    ((T.diff_sigma hu).symm.trans (T.diff_sigma_aux hu))

@[simp] lemma zeta_neg (P) : T.zeta (-P) = -T.zeta P := by
  rcases eq_or_ne P 0 with rfl | h
  · simp
  obtain ⟨u,rfl⟩ := pr_surjective P
  rw [←map_neg,T.zeta_coord (by simpa),T.zeta_coord h,map_neg,
    L_neg ((T.coord_lat _).not.mpr h),map_neg,Complex.ofReal_neg]
  ring

/-- The slope through P,Q (or zero if P,Q,P+Q contains zero). -/
def slope (P Q : Pt) : ℂ := T.zeta (P+Q) - T.zeta P - T.zeta Q

structure ChordData (P Q : Pt) : Prop where
  slope_eq : T.y P - T.y Q = T.slope P Q * (T.x P - T.x Q)
  tangent : T.x P = T.x Q → 3*T.x P^2 + T.A = T.slope P Q * (2*T.y P)
  x_add : T.x (P+Q) = T.slope P Q ^ 2 - T.x P - T.x Q
  y_add : T.y (P+Q) = T.slope P Q * (T.x P - T.x (P+Q)) - T.y P

lemma chord {P Q} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P+Q ≠ 0) : T.ChordData P Q := by
  have c : IsChord T.pair.g₂ (T.x P) (2*T.y P) (T.x Q) (2*T.y Q)
      (T.x (P+Q)) (2*T.y (P+Q)) (2*T.slope P Q) := by
    obtain ⟨u,rfl⟩ := pr_surjective P
    obtain ⟨v,rfl⟩ := pr_surjective Q
    have m : 2*T.slope (pr u) (pr v) = Chord.m T.tau (T.coord u) (T.coord v) / T.s := by
      rw [slope,Chord.m,←map_add,T.zeta_coord (by rwa [map_add]),T.zeta_coord hP,T.zeta_coord hQ]
      simp only [map_add,Complex.ofReal_add]; ring

    have yc (a) : 2*T.y (pr a) = ℘'[stdPair T.tau] (T.coord a) / T.s^3 := by
      rw [y_coord]; ring
    rw [T.scale.g₂,m,←map_add]
    simp only [x_coord,yc,map_add T.coord]
    have hx := (T.coord_lat _).not.mpr hP
    have hy := (T.coord_lat _).not.mpr hQ
    have hs : T.coord u + T.coord v ∉ lat T.tau := by rwa [←map_add,T.coord_lat,map_add]
    refine IsChord.scale ⟨Chord.slope hx hy hs,fun e ↦ ?_, Chord.X_add hx hy hs,
      Chord.Y_add hx hy hs⟩ T.sne
    rw [Chord.tangent hx hy hs,e,sub_self,mul_zero,zero_add]
  constructor
  · linear_combination c.slope / 2
  · intro e; unfold A; linear_combination c.tangent e / 2
  · rw [c.X]; ring
  · linear_combination c.Y / 2

lemma slope_swap (P Q) : T.slope P Q = T.slope Q P := by
  rw [slope,slope,add_comm]; ring

@[simp] lemma slope_neg (P Q) : T.slope (-P) (-Q) = -T.slope P Q := by
  rw [slope,slope,←neg_add,zeta_neg,zeta_neg,zeta_neg]; ring

@[simp] lemma slope_zero (P) : T.slope P 0 = 0 := by simp [slope]
@[simp] lemma slope_zero_left (P) : T.slope 0 P = 0 := by simp [slope]
lemma slope_of_sum {P Q} (h : P+Q = 0) : T.slope P Q = 0 := by
  rw [eq_neg_of_add_eq_zero_left h]; simp [slope]

open Classical in
lemma slope_formula {P Q} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P+Q ≠ 0) :
    T.slope P Q = if T.x P = T.x Q then (3*T.x P^2 + T.A) / (2*T.y P)
      else (T.y P - T.y Q)/(T.x P - T.x Q) := by
  have c := T.chord hP hQ h
  split
  · rename_i e
    rcases (T.x_eq_iff hP hQ).mp e with rfl|rfl
    · exact (eq_div_iff (mul_ne_zero two_ne_zero ((T.y_eq_zero _).not.mpr h))).mpr
        (c.tangent e).symm
    · exact (h (neg_add_cancel Q)).elim
  · rename_i e
    exact (eq_div_iff (sub_ne_zero.mpr e)).mpr c.slope_eq.symm

end Theta
end OAI.NumberTheory.RankCircuits.EC
