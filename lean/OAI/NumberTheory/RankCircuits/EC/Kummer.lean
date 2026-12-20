module
public import OAI.NumberTheory.RankCircuits.EC.Head

/-!
# Degree by primitive polynomial pairs on the Kummer quotient
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Curve
open Polynomial

variable {a b : ℤ} {F G : Type*} [Field F] [AddCommGroup G] (E : Curve a b F G)

structure Represents (f : G → G) (A B : F[X]) (d : ℕ) : Prop where
  num : Head A d 1
  den : Head B d 0
  eval : ∀ {P}, P ≠ 0 → E.Lift (f P) (A.eval (E.x P)) (B.eval (E.x P))

def HasDegree (f : G → G) (n : ℤ) : Prop :=
  f 0 = 0 ∧ ∃ (A B : F[X]) (d : ℕ), n = d ∧ E.Represents f A B d

lemma exists_x [IsAlgClosed F] (x : F) : ∃ P, P ≠ 0 ∧ E.x P = x := by
  obtain ⟨y,h⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+a*x+b) (by decide : 0 < 2)
  exact ⟨E.mkPt (show On a b x y from h),by simp⟩

lemma poly_ext [IsAlgClosed F] {A B : F[X]}
    (h : ∀ P, P ≠ 0 → A.eval (E.x P) = B.eval (E.x P)) : A = B :=
  Polynomial.funext fun x => by obtain ⟨P,p,rfl⟩ := E.exists_x x; exact h P p

variable {E} {f g : G → G} {A B : F[X]} {d : ℕ}

lemma Represents.coprime [IsAlgClosed F] (h : E.Represents f A B d) :
    IsCoprime A B := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F]
  intro x
  obtain ⟨P,p,rfl⟩ := E.exists_x x
  exact or_iff_not_imp_right.mpr (fun e => (h.eval p).nz (not_not.mp e))

lemma Represents.unique [IsAlgClosed F] (h : E.Represents f A B d)
    {A' B' d'} (h' : E.Represents f A' B' d') : A = A' ∧ B = B' := by
  have cross : A*B' = A'*B := E.poly_ext fun _ p => by
    obtain ⟨c,-,x,s⟩ := (h.eval p).match_scale (h'.eval p)
    rw [eval_mul,eval_mul,x,s]
    ring
  have m := h.num.monic
  have dvd : A ∣ A' := h.coprime.dvd_of_dvd_mul_right (cross ▸ dvd_mul_right _ _)
  have dvd' : A' ∣ A := h'.coprime.dvd_of_dvd_mul_right (cross.symm ▸ dvd_mul_right _ _)
  have := eq_of_monic_of_dvd_of_natDegree_le m h'.num.monic dvd
    (natDegree_le_of_dvd dvd' m.ne_zero)
  subst A'
  exact ⟨rfl,mul_left_cancel₀ m.ne_zero cross.symm⟩

namespace HasDegree

variable {n m : ℤ}

lemma nonneg (h : E.HasDegree f n) : 0 ≤ n := by
  obtain ⟨-,_,_,_,rfl,-⟩ := h
  positivity

lemma zero (E : Curve a b F G) : E.HasDegree (fun _ => 0) 0 :=
  ⟨rfl,1,0,0,rfl,.one,.zero,fun _ => by simpa using Lift.inf (E := E) one_ne_zero⟩

lemma eq_zero (h : E.HasDegree f 0) (P : G) : f P = 0 := by
  rcases eq_or_ne P 0 with rfl|p
  · exact h.1
  obtain ⟨-,U,V,d,hd,r⟩ := h
  obtain rfl : d = 0 := by omega
  exact (r.eval p).zero.mp (by simp [r.den.nil])

lemma id (E : Curve a b F G) : E.HasDegree (fun P => P) 1 :=
  ⟨rfl,X,1,1,rfl,.var,.of_lt (by simp),fun p => by simpa using Lift.aff E p⟩

lemma neg (h : E.HasDegree f n) : E.HasDegree (fun P => -f P) n := by
  obtain ⟨h0,_,_,_,rfl,r⟩ := h
  exact ⟨by simp [h0],_,_,_,rfl,r.num,r.den,fun p => (r.eval p).neg⟩

lemma comp (h : E.HasDegree f n) (k : E.HasDegree g m) :
    E.HasDegree (fun P => f (g P)) (n*m) := by
  obtain ⟨h0,_,_,d,rfl,r⟩ := h
  obtain ⟨k0,_,_,_,rfl,s⟩ := k
  obtain ⟨_,hx,xf,xi⟩ := r.num.compose s.num s.den
  obtain ⟨_,hy,yf,yi⟩ := r.den.compose s.num s.den
  refine ⟨by simp [k0,h0],_,_,_,(Int.natCast_mul ..).symm,hx,hy,?_⟩
  intro P p
  have l := s.eval p

  rcases eq_or_ne (g P) 0 with e|e
  · have z := l.zero.mpr e
    rw [e,h0,xi _ z,yi _ z,one_mul,zero_mul]
    exact Lift.inf (pow_ne_zero _ (l.nz z))
  · rw [xf _ _ (l.x e),yf _ _ (l.x e)]
    exact (r.eval e).scale (pow_ne_zero _ (l.zero.not.mpr e))

lemma extract {Y T : F[X]} (cop : IsCoprime Y T) (L M D : F[X]) :
    ∃ A B : F[X], ∀ z x s,
      L.eval z = x * Y.eval z →
      M.eval z = x * T.eval z + s * Y.eval z →
      D.eval z = s * T.eval z →
      A.eval z = x ∧ B.eval z = s := by
  obtain ⟨u,v,e⟩ := cop
  let q := L*u^2 + M*u*v + D*v^2
  refine ⟨L*u+L*u+M*v-Y*q, M*u+D*v+D*v-T*q,?_⟩
  intro z x s l m d
  have h := congrArg (eval z) e
  have hq : q.eval z = x*u.eval z + s*v.eval z := by
    simp only [eval_add,eval_mul,eval_pow,q,l,m,d]
    simp only [eval_add,eval_mul,eval_one] at h
    linear_combination (x*u.eval z + s*v.eval z)*h
  simp only [eval_add,eval_mul,eval_sub,eval_one,l,m,d,hq] at h ⊢
  exact ⟨by linear_combination x*h, by linear_combination s*h⟩

/-- Parallelogram, as a reflection principle.

By Bézout the symmetric Kummer matrix divided along the known
primitive pair yields another polynomial pair. This is done pointwise
on the affine line; degree then falls out by the heads of the first
two Kummer forms. -/
lemma reflect [IsAlgClosed F] (h : E.HasDegree f n) (k : E.HasDegree g m)
    {t} (q : E.HasDegree (fun P => f P - g P) t) :
    E.HasDegree (fun P => f P + g P) (2*(n+m) - t) := by
  obtain ⟨h0,x,s,i,rfl,h⟩ := h
  obtain ⟨k0,y,u,j,rfl,k⟩ := k
  obtain ⟨-,Y,T,l,rfl,q⟩ := q
  let L := kxx a b x s y u
  let M := 2 * kmid a b x s y u
  let D := kss x s y u
  obtain ⟨A',B',ex⟩ := extract q.coprime L M D
  have val (P) (p : P ≠ 0) :
      E.Lift (f P+g P) (A'.eval (E.x P)) (B'.eval (E.x P)) ∧
      (A'*Y).eval (E.x P) = L.eval (E.x P) ∧
      (B'*Y).eval (E.x P) = (M-A'*T).eval (E.x P) := by
    obtain ⟨x',s',lift,e,f',g'⟩ := E.k_reflect (h.eval p) (k.eval p) (q.eval p)
    specialize ex (E.x P) x' s'
    simp only [L,M,D,eval_kxx,eval_kmid,eval_kss,eval_sub,eval_mul,eval_ofNat] at ex ⊢
    obtain ⟨r,t'⟩ := ex e f' g'
    simp [r,t',lift,e,f']

  have eqA := E.poly_ext fun P p => (val P p).2.1
  have eqB := E.poly_ext fun P p => (val P p).2.2
  have xx : Head (A'*Y) (2*(i+j)) 1 := by
    rw [eqA]
    exact kxx_head a b h.num h.den k.num k.den
  have deg := xx.natDegree one_ne_zero
  rw [natDegree_mul (left_ne_zero_of_mul xx.monic.ne_zero) q.num.monic.ne_zero,
    q.num.natDegree one_ne_zero] at deg
  rw [←deg] at xx
  have num := xx.cancel q.num
  refine ⟨by simp [h0,k0],_,B',_,by omega,num,?_,fun p => (val _ p).1⟩
  apply Head.cancel _ q.num
  rw [eqB]
  have mid : Head M (A'.natDegree+l) 0 := by
    rw [deg]
    simpa [map_ofNat,M] using (kmid_head a b h.num h.den k.num k.den).scale 2
  simpa using mid.sub (num.mul q.den)

end HasDegree
end OAI.NumberTheory.RankCircuits.EC.Curve
