module
public import OAI.NumberTheory.RankCircuits.EC.Curve

/-!
# Kummer addition identities
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.EC.Curve

section
variable {R : Type*} [CommRing R] (a b : ℤ)

def kxx (x s y t : R) := (x*y - a*(s*t))^2 - 4*b*((s*t)*(x*t+y*s))
def kmid (x s y t : R) := (x*y + a*(s*t))*(x*t+y*s) + 2*b*(s*t)^2
def kss (x s y t : R) := (x*t-y*s)^2
end

variable {a b : ℤ} {F G : Type*} [Field F] [AddCommGroup G]
  (E : Curve a b F G)

structure Lift (P : G) (X S : F) : Prop where
  zero : S = 0 ↔ P = 0
  x : P ≠ 0 → X = E.x P * S
  nz : S = 0 → X ≠ 0

namespace Lift
variable {E} {P : G} {X S Y T : F}

lemma inf (h : X ≠ 0) : E.Lift 0 X 0 := ⟨by simp, by simp, fun _ => h⟩

lemma rat (hp : P ≠ 0) (hs : S ≠ 0) : E.Lift P (E.x P * S) S :=
  ⟨by simp [hp, hs], fun _ => rfl, fun h => (hs h).elim⟩

lemma aff (E : Curve a b F G) (hp : P ≠ 0) : E.Lift P (E.x P) 1 := by
  simpa using rat (E := E) hp one_ne_zero

lemma neg (h : E.Lift P X S) : E.Lift (-P) X S :=
  ⟨by simpa using h.zero, by simpa using h.x, h.nz⟩

lemma scale (h : E.Lift P X S) {c} (hc : c ≠ 0) : E.Lift P (X*c) (S*c) := by
  rcases eq_or_ne S 0 with rfl|hs
  · rw [h.zero.mp rfl,zero_mul]
    exact inf (mul_ne_zero (h.nz rfl) hc)
  · have hp := h.zero.not.mp hs
    rw [h.x hp,mul_assoc]
    exact rat hp (mul_ne_zero hs hc)

lemma match_scale (h : E.Lift P X S) (g : E.Lift P Y T) :
    ∃ c, c ≠ 0 ∧ X = Y*c ∧ S = T*c := by
  rcases eq_or_ne P 0 with rfl|hp
  · have hx := h.nz (h.zero.mpr rfl)
    have hy := g.nz (g.zero.mpr rfl)
    exact ⟨X/Y,div_ne_zero hx hy,(mul_div_cancel₀ _ hy).symm,
      by rw [h.zero.mpr rfl,g.zero.mpr rfl,zero_mul]⟩
  · have hs := h.zero.not.mpr hp
    have ht := g.zero.not.mpr hp
    rw [h.x hp,g.x hp]
    exact ⟨S/T,div_ne_zero hs ht,by rw [mul_assoc,mul_div_cancel₀ _ ht],
      (mul_div_cancel₀ _ ht).symm⟩

lemma recover (h : E.Lift P X S) {u v} (hv : v ≠ 0)
    (hx : Y*u = X*v) (hs : T*u = S*v) : E.Lift P Y T := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp [hv] at hx hs
    exact h.nz hs hx
  rw [←eq_div_iff hu,mul_div_assoc] at hx hs
  rw [hx,hs]
  exact h.scale (div_ne_zero hv hu)
end Lift

def Tensor (P Q : G) (A B C D : F) : Prop :=
  ∃ x s y t, E.Lift P x s ∧ E.Lift Q y t ∧ A = x*y ∧ B = x*t ∧ C = s*y ∧ D = s*t

namespace Tensor
variable {E} {P Q : G} {A B C D x s y t : F}

lemma swap (h : E.Tensor P Q A B C D) : E.Tensor Q P A C B D := by
  obtain ⟨_,_,_,_,p,q,rfl,rfl,rfl,rfl⟩ := h
  exact ⟨_,_,_,_,q,p,mul_comm ..,mul_comm ..,mul_comm ..,mul_comm ..⟩

lemma det (h : E.Tensor P Q A B C D) : A*D = B*C := by
  obtain ⟨_,_,_,_,-,-,rfl,rfl,rfl,rfl⟩ := h
  ring

lemma left (h : E.Tensor P Q (x*y) (x*t) (s*y) (s*t)) : E.Lift P x s := by
  obtain ⟨X,S,Y,T,p,q,a',b',c',d'⟩ := h
  rcases eq_or_ne T 0 with rfl|ht
  · exact p.recover (q.nz rfl) a' c'
  · exact p.recover ht b' d'

lemma right (h : E.Tensor P Q (x*y) (x*t) (s*y) (s*t)) : E.Lift Q y t :=
  left (Q := P) (y := x) (t := s) (by simpa [mul_comm] using h.swap)

end Tensor

variable {P Q : G}

lemma k_chord (hp : P ≠ 0) (hq : Q ≠ 0) (hr : P+Q ≠ 0) :
    kmid a b (E.x P) 1 (E.x Q) 1 - 2*E.y P*E.y Q =
      E.x (P+Q)*kss (E.x P) 1 (E.x Q) 1 := by
  obtain ⟨m,h⟩ := E.add hp hq hr
  rw [h.sum]
  have p := E.on hp
  have q := E.on hq
  unfold On at *
  unfold kmid kss
  linear_combination -(m*(E.x P-E.x Q)+E.y P-E.y Q)*h.slope - p - q

lemma k_diag (hp : P ≠ 0) :
    E.Tensor (P+P) 0
      (kxx a b (E.x P) 1 (E.x P) 1)
      (kmid a b (E.x P) 1 (E.x P) 1 - 2*E.y P*E.y P)
      (kmid a b (E.x P) 1 (E.x P) 1 + 2*E.y P*E.y P)
      (kss (E.x P) 1 (E.x P) 1) := by
  let d := 3*E.x P^2 + a
  let x := d^2 - 2*E.x P*(2*E.y P)^2
  have on := E.on hp
  have h : E.Lift (P+P) x ((2*E.y P)^2) := by
    rcases eq_or_ne (P+P) 0 with r|r
    · have z := (E.y_eq_zero P).mpr r
      have nd := (on.smooth E.smooth).resolve_right (by simp [z])
      simp [x,z,r]
      exact Lift.inf (pow_ne_zero _ nd)

    · obtain ⟨m,c⟩ := E.add hp hp r
      have md : m*(2*E.y P) = d := by unfold d; linear_combination c.dual
      rw [show x = E.x (P+P)*(2*E.y P)^2 by unfold x; rw [c.sum,←md]; ring]
      exact Lift.rat r (pow_ne_zero _ (mul_ne_zero E.smooth.two
        ((E.y_eq_zero P).not.mpr r)))
  refine ⟨_,_,_,_,h,Lift.inf one_ne_zero,?_,?_,?_,by simp [kss]⟩
  all_goals unfold On at on
  · unfold x d kxx; linear_combination 8*E.x P*on
  · unfold kmid; linear_combination -2*on
  · unfold kmid; linear_combination -2*on

lemma k_det {x y u v : F} (p : On a b x y) (q : On a b u v) :
    kxx a b x 1 u 1 * kss x 1 u 1 =
      (kmid a b x 1 u 1 - 2*y*v) * (kmid a b x 1 u 1 + 2*y*v) := by
  rw [mul_comm (_-_),←sq_sub_sq,mul_pow,mul_pow,p,q]
  unfold kxx kss kmid
  ring

lemma k_tensor (hp : P ≠ 0) (hq : Q ≠ 0) :
    E.Tensor (P+Q) (P-Q)
      (kxx a b (E.x P) 1 (E.x Q) 1)
      (kmid a b (E.x P) 1 (E.x Q) 1 - 2*E.y P*E.y Q)
      (kmid a b (E.x P) 1 (E.x Q) 1 + 2*E.y P*E.y Q)
      (kss (E.x P) 1 (E.x Q) 1) := by
  rcases eq_or_ne (P-Q) 0 with m|m
  · rw [m,sub_eq_zero.mp m]; exact E.k_diag hq
  rcases eq_or_ne (P+Q) 0 with u|u
  · rw [eq_neg_of_add_eq_zero_right u]
    simpa [sub_eq_add_neg] using (E.k_diag hp).swap
  have ne := (E.x_eq_iff hp hq).not.mpr (not_or.mpr ⟨mt sub_eq_zero.mpr m,
    mt eq_neg_iff_add_eq_zero.mp u⟩)
  have d : kss (E.x P) 1 (E.x Q) 1 ≠ 0 := by simp [kss,sub_ne_zero.mpr ne]
  have b' := E.k_chord hp hq u
  have c := E.k_chord hp (neg_ne_zero.mpr hq) (by rwa [←sub_eq_add_neg])
  rw [x_neg,y_neg,mul_neg,sub_neg_eq_add,←sub_eq_add_neg] at c
  refine ⟨_,_,_,_,Lift.aff E u,Lift.rat m d,?_,b',by rw [c,one_mul],by rw [one_mul]⟩
  apply mul_right_cancel₀ d
  rw [k_det (E.on hp) (E.on hq),b',c]; ring

lemma k_sym {x s y t} (p : E.Lift P x s) (q : E.Lift Q y t) :
    ∃ X S Y T, E.Lift (P+Q) X S ∧ E.Lift (P-Q) Y T ∧
      kxx a b x s y t = X*Y ∧ 2*kmid a b x s y t = X*T+S*Y ∧ kss x s y t = S*T := by
  rcases eq_or_ne P 0 with rfl|hp
  · have z := p.zero.mpr rfl
    have nx := p.nz z
    rw [z,zero_add,zero_sub]
    exact ⟨_,_,_,_,q.scale nx, q.neg.scale nx, by unfold kxx; ring,
      by unfold kmid; ring, by unfold kss; ring⟩
  rcases eq_or_ne Q 0 with rfl|hq
  · have z := q.zero.mpr rfl
    have ny := q.nz z
    rw [z,add_zero,sub_zero]
    exact ⟨_,_,_,_,p.scale ny,p.scale ny,by unfold kxx; ring,
      by unfold kmid; ring, by unfold kss; ring⟩
  obtain ⟨_,_,_,_,u,v,e,f,g,h⟩ := E.k_tensor hp hq
  have ne := mul_ne_zero (p.zero.not.mpr hp) (q.zero.not.mpr hq)
  rw [p.x hp,q.x hq]
  refine ⟨_,_,_,_,u.scale ne,v.scale ne,?_,?_,?_⟩
  · unfold kxx at *
    linear_combination (s*t)^2*e
  · unfold kmid at *
    linear_combination (s*t)^2*f + (s*t)^2*g
  · unfold kss at *
    linear_combination (s*t)^2*h

lemma k_reflect {x s y t m n} (p : E.Lift P x s) (q : E.Lift Q y t) (r : E.Lift (P-Q) m n) :
    ∃ X S, E.Lift (P+Q) X S ∧
      kxx a b x s y t = X*m ∧ 2*kmid a b x s y t = X*n+S*m ∧ kss x s y t = S*n := by
  obtain ⟨_,_,_,_,u,v,A,C,D⟩ := E.k_sym p q
  obtain ⟨c,hc,rfl,rfl⟩ := v.match_scale r
  rw [A,C,D]
  exact ⟨_,_,u.scale hc,by ring,by ring,by ring⟩

end OAI.NumberTheory.RankCircuits.EC.Curve
