module
public import OAI.NumberTheory.RankCircuits.EC.Model
public import OAI.NumberTheory.RankCircuits.EC.Addition

/-!
# Transporting theta across automorphisms of ℂ
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Model

variable (E : Model)

/-- Lifts matched by the automorphism. -/
def fiber (g : ℂ ≃+* ℂ) : AddSubgroup (Z × Z) where
  carrier := {x | E.auto g (pr x.1) = pr x.2}
  add_mem' := by simp; intros; simp_all
  neg_mem' := by simp
  zero_mem' := by simp

abbrev Match (g : ℂ ≃+* ℂ) := ↥(E.fiber g)

variable {g : ℂ ≃+* ℂ}

def first : E.Match g →+ Z :=
  (AddMonoidHom.fst _ _).comp (E.fiber g).subtype

def second : E.Match g →+ Z :=
  (AddMonoidHom.snd _ _).comp (E.fiber g).subtype

def point : E.Match g →+ Pt := pr.comp E.first

lemma match_eq (x : E.Match g) : E.auto g (pr (E.first x)) = pr (E.second x) := x.property

lemma pr_first (x : E.Match g) : pr (E.first x) = E.point x := rfl
lemma pr_second (x : E.Match g) : pr (E.second x) = E.auto g (E.point x) := (E.match_eq x).symm

/-- Ratio of leading terms after transport, on matched lifts. -/
def ratio (x : E.Match g) : ℂ :=
  g (E.T.lead (E.first x)) / E.T.lead (E.second x)

@[simp] lemma ratio_ne (x : E.Match g) : E.ratio x ≠ 0 := by simp [ratio]
@[simp] lemma ratio_zero : E.ratio (0 : E.Match g) = 1 := by simp [ratio]

lemma eps_ratio {x : E.Match g} (h : E.point x = 0) :
    E.ratio x = g (eps (E.first x)) / eps (E.second x) := by
  rw [ratio,E.T.lead_of_period h,E.T.lead_of_period (by simp [pr_second,h])]

lemma ratio_sq {x : E.Match g} (h : E.point x = 0) : E.ratio x ^ 2 = 1 := by
  rw [E.eps_ratio h,div_pow,←map_pow,eps_sq h,eps_sq (by simp [pr_second,h]),map_one,div_one]

lemma lead_ratio (x : E.Match g) :
    g (E.T.lead (E.first x)) = E.ratio x * E.T.lead (E.second x) := by simp [ratio]

lemma sigma_ratio (x : E.Match g) :
    g (E.T.sigma (E.first x)) = E.ratio x * E.T.sigma (E.second x) := by
  by_cases h : E.point x = 0
  · rw [(E.T.sigma_eq_zero _).mpr h,
      (E.T.sigma_eq_zero _).mpr (by simp [pr_second,h]),map_zero,mul_zero]
  rw [←E.T.lead_of_ne h,←E.T.lead_of_ne (by simp [pr_second,h]),lead_ratio]

lemma X_ratio (x : E.Match g) :
    g (E.T.X (E.first x)) = E.ratio x ^ 2 * E.T.X (E.second x) := by
  by_cases h : E.point x = 0
  · rw [E.T.X_period h,E.T.X_period (by simp [pr_second,h]),E.ratio_sq h,map_one,mul_one]
  rw [E.T.X_of_ne h,E.T.X_of_ne (by simp [pr_second,h]),map_mul,map_pow,
    sigma_ratio,←match_eq,auto_x]
  ring

lemma Y_ratio (x : E.Match g) :
    g (E.T.Y (E.first x)) = E.ratio x ^ 3 * E.T.Y (E.second x) := by
  by_cases h : E.point x = 0
  · rw [E.T.Y_period h,E.T.Y_period (by simp [pr_second,h]),pow_succ,E.ratio_sq h,
      E.eps_ratio h,map_neg,mul_neg,one_mul,div_mul_cancel₀ _ (eps_ne _)]
  rw [E.T.Y_of_ne h,E.T.Y_of_ne (by simp [pr_second,h]),map_mul,map_pow,
    sigma_ratio,←match_eq,auto_y]
  ring

@[simp] lemma ratio_neg (x : E.Match g) : E.ratio (-x) = E.ratio x := by
  by_cases h : E.point x = 0
  · rw [E.eps_ratio (by simp [h]), E.eps_ratio h,map_neg,map_neg,eps_neg,eps_neg]
  apply mul_right_cancel₀ (show E.T.sigma (E.second (-x)) ≠ 0 by
    rw [Ne,Theta.sigma_eq_zero,pr_second]; simp [h])
  rw [←sigma_ratio,map_neg,Theta.sigma_neg,map_neg,sigma_ratio,map_neg,Theta.sigma_neg,mul_neg]

lemma ratio_period {l : E.Match g} (hl : E.point l = 0) (x : E.Match g) :
    E.ratio (x+l) = E.ratio x * E.ratio l *
      (g (phase (E.first l) (E.first x)) / phase (E.second l) (E.second x)) := by
  rw [add_comm,E.eps_ratio hl,ratio,map_add,map_add,E.T.lead_period hl,
    E.T.lead_period (by simp [pr_second,hl])]
  simp only [mult,map_mul,ratio]
  ring

lemma ratio_double (x : E.Match g) : E.ratio (x+x) = E.ratio x ^ 4 := by
  by_cases h : E.point (x+x) = 0
  · by_cases hx : E.point x = 0
    · rw [E.ratio_period hx,phase_self,phase_self,map_one,div_one,mul_one,←sq,
        show 4 = 2*2 from rfl,pow_mul,E.ratio_sq hx,one_pow]
    have h2 : pr (E.second x) ≠ 0 := by simp [pr_second,hx]
    rw [E.eps_ratio h,div_eq_iff (eps_ne _),map_add,map_add]
    have e : pr (E.first x) + pr (E.first x) = 0 := (E.point.map_add ..).symm.trans h
    rw [E.T.eps_double hx e,E.T.eps_double h2 (by rw [←match_eq,←map_add,e,map_zero])]
    simp only [map_mul,map_neg,map_add,map_pow,map_ofNat,sigma_ratio,E.fits.A,map_intCast]
    rw [←match_eq,auto_x]
    ring
  · apply mul_right_cancel₀ (show E.T.sigma (E.second (x+x)) ≠ 0 by
      rw [Ne,Theta.sigma_eq_zero,pr_second]; simpa only [map_eq_zero_iff _ (E.auto g).injective])
    rw [←sigma_ratio,map_add,map_add,Theta.sigma_double,Theta.sigma_double,
      map_mul,map_mul,map_pow,map_neg,map_ofNat,sigma_ratio,←match_eq,auto_y]
    ring

lemma ratio_parallelogram (x y : E.Match g) :
    E.ratio (x+y) * E.ratio (x-y) = E.ratio x ^ 2 * E.ratio y ^ 2 := by
  have eqcase (u v : E.Match g) (he : E.point (u-v) = 0) :
      E.ratio (u+v) * E.ratio (u-v) = E.ratio u ^ 2 * E.ratio v ^ 2 := by
    generalize hv : u-v = l at he
    obtain rfl : u = v+l := by rw [←hv]; abel
    rw [add_right_comm,E.ratio_period he (v+v),E.ratio_period he v,ratio_double,
      map_add,map_add,phase.add_right,phase.add_right,map_mul]
    ring
  by_cases h : E.point (x-y) = 0
  · exact eqcase _ _ h
  by_cases h' : E.point (x+y) = 0
  · rw [mul_comm]
    simpa [←sub_eq_add_neg] using eqcase x (-y) (by rwa [sub_neg_eq_add])
  have ne {z : E.Match g} (h : E.point z ≠ 0) : E.T.sigma (E.second z) ≠ 0 := by
    rw [Ne,Theta.sigma_eq_zero,pr_second,map_eq_zero_iff _ (E.auto g).injective]; exact h
  apply mul_right_cancel₀ (mul_ne_zero (ne h') (ne h))
  rw [mul_mul_mul_comm,←sigma_ratio,←sigma_ratio,←map_mul,map_add,map_sub,map_add,map_sub,
    Theta.add_sigma,Theta.add_sigma,map_sub,map_mul,map_mul,map_pow,map_pow,
    sigma_ratio,sigma_ratio,X_ratio,X_ratio]
  ring

def cross (x y : E.Match g) : ℂ := E.ratio (x+y) / (E.ratio x * E.ratio y)

lemma cross_symm (x y : E.Match g) : E.cross x y = E.cross y x := by
  rw [cross,cross,add_comm,mul_comm]

@[simp] lemma cross_ne (x y : E.Match g) : E.cross x y ≠ 0 := by simp [cross]

@[simp] lemma cross_zero (x : E.Match g) : E.cross x 0 = 1 := by simp [cross]

private lemma cross_mid (x y z : E.Match g) :
    E.cross x (y+z) * E.cross x (y-z) = E.cross x y ^ 2 := by
  unfold cross
  rw [div_mul_div_comm,←add_assoc,←add_sub_assoc,E.ratio_parallelogram,
    mul_mul_mul_comm (E.ratio x) _ (E.ratio x) _,E.ratio_parallelogram y z]
  mon_eq

private lemma cross_twice (x y : E.Match g) : E.cross x (y+y) = E.cross x y ^ 2 := by
  rw [←E.cross_mid x y y,sub_self,cross_zero,mul_one]

private lemma cross_add_twice (x y z : E.Match g) :
    E.cross x (y+(z+z)) = E.cross x y * E.cross x (z+z) := by
  apply mul_right_cancel₀ (E.cross_ne x y)
  rw [←add_assoc]
  conv => lhs; rhs; rw [←add_sub_cancel_right y z]
  rw [cross_mid,←E.cross_mid _ _ (y-z),
    show y+z+(y-z) = y+y by abel, show y+z-(y-z) = z+z by abel,cross_twice]
  ring

lemma cross_period (x : E.Match g) {l} (hl : E.point l = 0) :
    E.cross x l = g (phase (E.first l) (E.first x)) / phase (E.second l) (E.second x) := by
  rw [cross,E.ratio_period hl]
  mon_eq

private lemma cross_add_period (x y : E.Match g) {l} (hl : E.point l = 0) :
    E.cross x (y+l) = E.cross x y * E.cross x l := by
  rw [E.cross_period x hl,cross,cross,←add_assoc,E.ratio_period hl,E.ratio_period hl y,
    map_add,map_add,phase.add_right,phase.add_right,map_mul]
  mon_eq

def transport (g : ℂ ≃+* ℂ) (x : Z) : E.Match g :=
  ⟨(x, (E.auto g (pr x)).up), (pr_up _).symm⟩

@[simp] lemma first_transport (x) : E.first (E.transport g x) = x := rfl

lemma cross_add (x y z : E.Match g) : E.cross x (y+z) = E.cross x y * E.cross x z := by
  let u := E.transport g (Z.frac 2 (E.first z))
  have hu : E.point (z-(u+u)) = 0 := by
    rw [←pr_first,map_sub,map_add]
    simp [u, ←two_nsmul]
  have e : z = (u+u)+(z-(u+u)) := by abel
  rw [e,←add_assoc,E.cross_add_period _ _ hu,E.cross_add_period _ _ hu,cross_add_twice,
    mul_assoc]

/-- Polarization of the transport ratio. -/
def polar (g : ℂ ≃+* ℂ) : Bichar (E.Match g) ℂ where
  toFun := E.cross
  nz := E.cross_ne
  right := E.cross_add
  left x y z := by rw [cross_symm,cross_add,E.cross_symm x,E.cross_symm y]

lemma ratio_add (x y : E.Match g) :
    E.ratio (x+y) = E.ratio x * E.ratio y * E.polar g x y := by
  change _ = _ * E.cross x y
  unfold cross; mon_eq

lemma polar_self (x : E.Match g) : E.polar g x x = E.ratio x ^ 2 := by
  change E.cross _ _ = _
  rw [cross,ratio_double]
  mon_eq

lemma ratio_nsmul (n : ℕ) (x : E.Match g) : E.ratio (n • x) = E.ratio x ^ (n^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,ratio_add,ih,Bichar.nsmul_left,polar_self]
    ring

lemma phase_natural {n : ℕ} (x y : E.Match g)
    (hx : E.point (n • x) = 0) (hy : E.point (n • y) = 0) :
    g (phase (E.first x) (E.first y) ^ (n*2)) = phase (E.second x) (E.second y) ^ (n*2) := by
  have h : E.cross y (n • x) = E.cross x (n • y) := by
    rw [cross_symm]
    change E.polar g _ _ = E.polar g _ _
    rw [Bichar.nsmul_left,Bichar.nsmul_right]
  rw [E.cross_period y hx,E.cross_period x hy] at h

  simp only [map_nsmul,phase.nsmul_left] at h
  rw [phase_swap (E.first y),phase_swap (E.second y),inv_pow,inv_pow,map_inv₀,inv_div_inv,
    div_eq_div_iff (by simp) (by simp)] at h
  rw [pow_mul,pow_mul,map_pow,sq,sq]
  exact h

lemma chi_natural {n : ℕ} {x y x' y' : Grid n}
    (hx : E.auto g x = (x' : Pt)) (hy : E.auto g y = (y' : Pt)) :
    g (Grid.chi n x y) = Grid.chi n x' y' := by
  let a : E.Match g := ⟨(y.up,y'.up), by
    change E.auto g (pr y.up) = pr y'.up; simpa⟩
  let b : E.Match g := ⟨(x.up,x'.up), by
    change E.auto g (pr x.up) = pr x'.up; simpa⟩
  rw [Grid.chi_def,Grid.chi_def]
  refine E.phase_natural (n := n) a b ?_ ?_
  · rw [map_nsmul]
    change n • pr y.up = 0
    rw [Grid.pr_up,Grid.val_killed]
  · rw [map_nsmul]
    change n • pr x.up = 0
    rw [Grid.pr_up,Grid.val_killed]

end Model
end OAI.NumberTheory.RankCircuits.EC
