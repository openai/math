module

public import OAI.NumberTheory.Transcendence.Modularity.Switch.Short
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Trajectory

/-!
# A chart for 3- and 5-torsion, and a cover

Coordinates from Tate (Kubert) normal form. We use a homogeneous version:
instead of scaling to canonical form, track also a differential.
In the short model the parameters are particularly easy to derive from
duplication. We can also get the symmetric 5-line invariant.

For variation we pull back along the cone on the Klein polyhedron;
this yields simultaneous lifts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Switch

namespace Kind

variable {R : Type} [CommRing R]

/-- Twelve times x-coordinate. -/
def X (k : Kind) (r s : R) : R :=
  match k with
  | three => r^2
  | five => (s-r)^2 - 4*r*s

/-- Twice y-coordinate. -/
def Y (k : Kind) (r s : R) : R :=
  match k with
  | three => s
  | five => -r*s^2

/-- Twice slope at the point. -/
def L (k : Kind) (r s : R) : R :=
  match k with
  | three => r
  | five => s-r

def C (k : Kind) (r s : R) : R := k.X r s ^ 2 - 24*k.L r s*k.Y r s

def D (k : Kind) (r s : R) : R :=
  -(k.X r s ^ 3) + 36*k.L r s*k.Y r s*k.X r s - 216*k.Y r s ^ 2

theorem equation (k : Kind) (r s : R) :
    432*k.Y r s ^ 2 = k.X r s ^ 3 - 3*k.C r s*k.X r s - 2*k.D r s := by
  unfold C D; ring

variable {S : Type} [CommRing S]

theorem map_X (k : Kind) (f : R →+* S) (r s : R) :
    f (k.X r s) = k.X (f r) (f s) := by cases k <;> simp [X,map_ofNat]

theorem map_Y (k : Kind) (f : R →+* S) (r s : R) :
    f (k.Y r s) = k.Y (f r) (f s) := by cases k <;> simp [Y]

theorem map_L (k : Kind) (f : R →+* S) (r s : R) :
    f (k.L r s) = k.L (f r) (f s) := by cases k <;> simp [L]

theorem map_C (k : Kind) (f : R →+* S) (r s : R) :
    f (k.C r s) = k.C (f r) (f s) := by simp [C,map_X,map_Y,map_L,map_ofNat]

theorem map_D (k : Kind) (f : R →+* S) (r s : R) :
    f (k.D r s) = k.D (f r) (f s) := by simp [D,map_X,map_Y,map_L,map_ofNat]

def tNum (r s : R) := r^2 - 11*r*s - s^2

theorem C_five (r s : R) :
    five.C r s = tNum r s ^ 2 + 10*(r*s)*tNum r s + 5*(r*s)^2 := by
  simp [C,X,L,Y,tNum]; ring

theorem D_five (r s : R) :
    five.D r s = -(r^2+s^2)*(tNum r s ^ 2 + 4*(r*s)*tNum r s - (r*s)^2) := by
  simp [D,X,L,Y,tNum]; ring

theorem disc_five (r s : R) :
    five.C r s ^ 3 - five.D r s ^ 2 = 1728*(r*s)^5*tNum r s := by
  rw [C_five,D_five]; unfold tNum; ring

/-! ## Cone cover -/

def rParam (k : Kind) (l m u v : R) : R :=
  match k with
  | three => l * u
  | five => l * u^5 + m * v^5

def sParam (k : Kind) (l m u v : R) : R :=
  match k with
  | three => m * (u^3-v^3)
  | five => m * u^5 - l * v^5

theorem map_rParam (k : Kind) (f : R →+* S) (l m u v : R) :
    f (k.rParam l m u v) = k.rParam (f l) (f m) (f u) (f v) := by
  cases k <;> simp [rParam]

theorem map_sParam (k : Kind) (f : R →+* S) (l m u v : R) :
    f (k.sParam l m u v) = k.sParam (f l) (f m) (f u) (f v) := by
  cases k <;> simp [sParam]

def Constants (k : Kind) (l m : R) : Prop :=
  match k with
  | three => l^2 = 3 ∧ 3*(l*m) = 1 ∧ 27*m^2 = 1
  | five => l^2+m^2 = 5 ∧ l^2-m^2 = 11*l*m ∧ 5*(l*m)^2 = 1

theorem Constants.map {k : Kind} {l m : R} (h : k.Constants l m) (f : R →+* S) :
    k.Constants (f l) (f m) := by
  cases k <;> obtain ⟨a,b,c⟩ := h <;>
    exact ⟨by simpa [map_ofNat] using congrArg f a,
      by simpa [map_ofNat] using congrArg f b, by simpa [map_ofNat] using congrArg f c⟩

theorem Constants.param {k : Kind} {l m : R} (h : k.Constants l m) (u v : R) :
    k.C (k.rParam l m u v) (k.sParam l m u v) = k.c₄ u v ∧
    k.D (k.rParam l m u v) (k.sParam l m u v) = k.c₆ u v := by
  cases k with
  | three =>
    obtain ⟨a,b,c⟩ := h
    simp only [C,D,rParam,sParam,X,Y,L,c₄,c₆,mul_pow,a]
    constructor
    · linear_combination -8*u*(u^3-v^3)*b
    · linear_combination 36*u^3*(u^3-v^3)*b - 8*(u^3-v^3)^2*c
  | five =>
    obtain ⟨a,b,c⟩ := h
    let r := five.rParam l m u v
    let s := five.sParam l m u v
    have e : r*s = l*m*(u^10-11*u^5*v^5-v^10) := by
      simp only [r,s,rParam,sParam]
      linear_combination -u^5*v^5*b
    have d : r^2+s^2 = 5*(u^10+v^10) := by
      simp only [r,s,rParam,sParam]
      linear_combination (u^10+v^10)*a
    have t : tNum r s = 125*(l*m)*u^5*v^5 := by
      simp only [tNum,r,s,rParam,sParam]
      linear_combination (u^10+11*u^5*v^5-v^10)*b
    rw [C_five,D_five,d,t,e]
    constructor
    · linear_combination (norm := (simp only [c₄]; ring)) five.c₄ u v * c
    · linear_combination (norm := (simp only [c₆]; ring)) five.c₆ u v * c

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

theorem constants (k : Kind) : ∃ l m : K, k.Constants l m := by
  cases k with
  | three =>
    obtain ⟨l,h⟩ := IsAlgClosed.exists_pow_nat_eq (3 : K) (by decide : 0 < 2)
    exact ⟨l,l/9,h,by linear_combination h/3,by linear_combination h/3⟩
  | five =>
    obtain ⟨α,a⟩ := IsAlgClosed.exists_pow_nat_eq (1/5 : K) (by decide : 0 < 2)
    obtain ⟨l,h⟩ := IsAlgClosed.exists_pow_nat_eq ((5+11*α)/2) (by decide : 0 < 2)
    have nz : l ≠ 0 := by grobner
    refine ⟨l,α/l,?_,?_,?_⟩ <;> field_simp <;> grobner

theorem Constants.surj {k : Kind} {l m : K} (h : k.Constants l m) (r s : K) :
    ∃ u v, k.rParam l m u v = r ∧ k.sParam l m u v = s := by
  cases k with
  | three =>
    obtain ⟨-,b,-⟩ := h
    obtain ⟨v,e⟩ := IsAlgClosed.exists_pow_nat_eq ((3*m*r)^3-3*l*s) (by decide : 0 < 3)
    simp only [rParam,sParam]
    exact ⟨3*m*r,v,by linear_combination r*b,by rw [e]; linear_combination s*b⟩
  | five =>
    obtain ⟨a,-⟩ := h
    obtain ⟨u,e⟩ := IsAlgClosed.exists_pow_nat_eq ((l*r+m*s)/5) (by decide : 0 < 5)
    obtain ⟨v,f⟩ := IsAlgClosed.exists_pow_nat_eq ((m*r-l*s)/5) (by decide : 0 < 5)
    refine ⟨u,v,?_⟩
    simp only [rParam,sParam,e,f]
    exact ⟨by linear_combination r*a/5,by linear_combination s*a/5⟩

theorem cover (k : Kind) (r s : K) :
    ∃ u v, k.c₄ u v = k.C r s ∧ k.c₆ u v = k.D r s := by
  obtain ⟨l,m,h⟩ := k.constants (K := K)
  obtain ⟨u,v,rfl,rfl⟩ := h.surj r s
  exact ⟨u,v,(h.param u v).1.symm,(h.param u v).2.symm⟩

end Kind

open Polynomial in
theorem Trajectory.Sol.param_lift
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {k : Kind} {T : Trajectory K} {c d : K} (h : T.Sol k c d)
    {r s : K} (hc : k.C r s = c) (hd : k.D r s = d) :
    ∃ p q : K[X], p.eval 0 = r ∧ q.eval 0 = s ∧ k.C p q = T.c ∧ k.D p q = T.d := by
  obtain ⟨l,m,g⟩ := k.constants (K := K)
  obtain ⟨a,b,rfl,rfl⟩ := g.surj r s
  rw [(g.param a b).1] at hc
  rw [(g.param a b).2] at hd
  obtain ⟨u,v,hu,hv,ec,ed⟩ := h.lift hc hd
  obtain ⟨e₁,e₂⟩ := (g.map C).param u v
  refine ⟨_,_,?_,?_,e₁.trans ec,e₂.trans ed⟩
  · simpa only [coe_evalRingHom,hu,hv,eval_C] using
      k.map_rParam (evalRingHom 0) (C l) (C m) u v
  · simpa only [coe_evalRingHom,hu,hv,eval_C] using
      k.map_sParam (evalRingHom 0) (C l) (C m) u v

open Kind

variable {K : Type} [Field K]

structure Captures (k : Kind) (a b : K) {E : EC K} (P : E.Pt) (r s : K) : Prop where
  c : k.C r s = 144*a
  d : k.D r s = -1728*b
  x : k.X r s = 12*P.x
  y : k.Y r s = 2*P.y

variable [CharZero K] {a b : K} {E : EC K} {P : E.Pt} {r s : K} (h : Short E a b)

include h in
theorem Short.captures_of {k : Kind} (hp : P.IsAff)
    (hx : k.X r s = 12*P.x) (hy : k.Y r s = 2*P.y)
    (hl : k.L r s * P.y = 3*(P.x^2-a)) :
    Captures k a b P r s := by
  have hc : k.C r s = 144*a := by
    rw [C,hx,hy]
    linear_combination -48*hl
  refine ⟨hc,?_,hx,hy⟩
  have e := k.equation r s
  rw [hc,hx,hy] at e
  linear_combination e/2 - 864*h.equation hp

include h in
theorem Short.chart (k : Kind) (hp : P.IsAff) (ht : k.p • P = 0) :
    ∃ r s, Captures k a b P r s := by
  cases k with
  | three =>
    obtain ⟨m,e,x⟩ := h.tangent_three hp ht
    refine ⟨2*m,2*P.y,h.captures_of hp ?_ rfl e⟩
    simp only [X]
    linear_combination -4*x
  | five =>
    have hd := aff_double hp ht
    obtain ⟨m,e,x,y⟩ := h.tangent hp hd
    obtain ⟨n,_,x',y'⟩ := h.tangent hd ((four_five ht).symm ▸ hp.neg)
    rw [four_five ht,hp.x_neg] at x' y'
    rw [h.y_neg hp] at y'
    have δ : (n-m)*(m+n) = (2 • P).x - P.x := by linear_combination x - x'
    refine ⟨n-m,m+n,h.captures_of hp ?_ ?_ ?_⟩
    · simp only [X]
      linear_combination -4*δ - 4*x
    · simp only [Y]
      linear_combination - (m+n)*δ - y + y'
    · simp only [L]
      linear_combination e

namespace Captures

theorem slope {k : Kind} (g : Captures k a b P r s) :
    2*(k.L r s/2)*P.y = 3*(P.x^2-a) := by
  have e := g.c
  rw [C,g.x,g.y] at e
  linear_combination -e/48

include h

theorem double (hp : P.IsAff) (g : Captures five a b P r s) :
    (2 • P).IsAff ∧ Captures five a b (2 • P) (-s) r := by
  obtain ⟨hd,hx,hy⟩ := h.double hp g.slope
  refine ⟨hd, ?_, ?_, ?_, ?_⟩
  · rw [← g.c, C_five, C_five]; unfold tNum; ring
  · rw [← g.d, D_five, D_five]; unfold tNum; ring
  · rw [hx, show P.x = five.X r s / 12 by rw [g.x]; ring]
    simp only [X,L]; ring
  · rw [hy,hx, show P.x = five.X r s / 12 by rw [g.x]; ring,
      show P.y = five.Y r s / 2 by rw [g.y]; ring]
    simp only [X,Y,L]; ring

theorem tors {k : Kind} (hp : P.IsAff) (g : Captures k a b P r s) :
    k.p • P = 0 := by
  cases k with
  | three =>
    change (2+1) • P = 0
    rw [succ_nsmul,add_eq_zero_iff_eq_neg]
    obtain ⟨hd,hx,hy⟩ := h.double hp g.slope
    have dx : (2 • P).x = P.x := by
      have gx := g.x
      simp only [X] at gx; simp only [L] at hx
      linear_combination hx + gx/4
    exact hd.ext hp.neg (by rw [hp.x_neg,dx]) (by rw [hy,dx,h.y_neg hp]; ring)
  | five =>
    change (2*2+1) • P = 0
    rw [succ_nsmul, mul_smul, add_eq_zero_iff_eq_neg]
    obtain ⟨hd,d⟩ := g.double h hp
    obtain ⟨he,e⟩ := d.double h hd
    have ex := e.x
    have ey := e.y
    have gx := g.x
    have gy := g.y
    simp only [X] at ex gx
    simp only [Y] at ey gy
    apply he.ext hp.neg
    · rw [hp.x_neg]; linear_combination (gx-ex)/12
    · rw [h.y_neg hp]; linear_combination - (gy+ey)/2

end Captures

/-- Symmetric in the two x-coordinates on the line. -/
def fiveParam (a x z : K) :=
  4*(x^2+x*z+z^2-3*a)/(z-x)^2 - 11

omit [CharZero K] in
theorem fiveParam_symm (a x z : K) : fiveParam a x z = fiveParam a z x := by
  rw [fiveParam, fiveParam, sub_sq_comm]; ring

omit [CharZero K] in
theorem map_fiveParam {M : Type} [Field M] (f : K →+* M) (a x z : K) :
    f (fiveParam a x z) = fiveParam (f a) (f x) (f z) := by simp [fiveParam,map_ofNat]

include h in
theorem Short.atFive (hp : P.IsAff) (ht : 5 • P = 0) :
    AtFive E.j (fiveParam a P.x (2 • P).x) := by
  obtain ⟨r,s,g⟩ := h.chart five hp ht
  have gx : P.x = five.X r s / 12 := by rw [g.x]; ring
  have gz : (2 • P).x = five.X (-s) r / 12 := by rw [(g.double h hp).2.x]; ring
  have ga : a = five.C r s / 144 := by rw [g.c]; ring
  have eq : (2 • P).x - P.x = r*s := by rw [gx,gz]; simp only [X]; ring
  have n : r*s ≠ 0 := eq ▸ sub_ne_zero.mpr (h.x_double_ne hp ht)
  let t := fiveParam a P.x (2 • P).x
  have en : tNum r s = t*(r*s) := by
    unfold t fiveParam
    rw [eq,gx,gz,ga]
    have nr := left_ne_zero_of_mul n
    have ns := right_ne_zero_of_mul n
    field_simp
    simp only [tNum,C,L,X,Y]
    ring
  have c : 144*a = (t^2+10*t+5)*(r*s)^2 := by rw [←g.c,C_five,en]; ring
  have d := disc_five r s
  rw [g.c,g.d,en] at d
  change E.j*t = (t^2+10*t+5)^3
  apply mul_right_cancel₀ (pow_ne_zero 6 n)
  rw [show (r*s)^6 = ((r*s)^2)^3 from pow_mul (r*s) 2 3]
  conv_rhs => rw [← mul_pow, ←c]
  linear_combination -E.j*d/1728 + 1728*h.j_eq

end OAI.NumberTheory.Transcendence.Modularity.Switch
