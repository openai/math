module

public import OAI.NumberTheory.RankCircuits.XL.EC.Prism
public import OAI.NumberTheory.RankCircuits.XL.EC.Beacon
public import OAI.NumberTheory.RankCircuits.XL.EC.Coral

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

variable {F : Type} [Field F] [CharZero F]

def Glow (a b : F) : Prop :=
  ∃ x y : F, Transcendental ℚ x ∧ y^2 = x^3+a*x+b

lemma Glow.scale {a b A B d : F} (h : Glow a b)
    (n : d ≠ 0) (k : IsAlgebraic ℚ d) (s : IsSquare d)
    (ea : A = d^2*a) (eb : B = d^3*b) : Glow A B := by
  obtain ⟨x,y,t,e⟩ := h
  obtain ⟨u,q⟩ := s
  refine ⟨d*x,d*u*y,?_,?_⟩
  · intro alg
    apply t
    rw [show x = (d*x)/d by rw [mul_div_cancel_left₀ _ n]]
    prism_alg
  · rw [ea,eb,mul_pow,e,q]
    kron_eq

lemma Lights.on (l : Lights F) (r : ℚ) : IsSquare (r : F) := by
  obtain ⟨x,e⟩ := l.sqrt r
  exact ⟨x,by rw [← e,sq]⟩

variable {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic]

lemma Glow.spill (g : Glow (E.a₄ : F) E.a₆) : Spill E F := by
  obtain ⟨x,y,t,e⟩ := g
  exact ⟨Pt.mk _ x y (by simpa [spread]), t⟩

lemma ratio {K : Type} [Field K] [CharZero K] {D : WeierstrassCurve K}
    [D.IsShortNF] [D.IsElliptic] {a b : K} (u : a ≠ 0) (v : b ≠ 0)
    (e : D.j * (4*a^3+27*b^2) = 6912*a^3) :
    ∃ r : K, r ≠ 0 ∧ D.a₄ = r^2*a ∧ D.a₆ = r^3*b := by
  have k : D.a₄^3*b^2 = a^3*D.a₆^2 := by kron_ideal [e,short_j D]
  have x : D.a₄ ≠ 0 := by kron_ideal [k,u,short_nd D]
  have y : D.a₆ ≠ 0 := by kron_ideal [k,v,x]
  refine ⟨(a*D.a₆)/(b*D.a₄),div_ne_zero (mul_ne_zero u y) (mul_ne_zero v x),?_,?_⟩ <;>
    field_simp <;> kron_ideal [k]

lemma glow_spill (l : Lights F) (a b : ℚ) (u : a ≠ 0) (v : b ≠ 0)
    (e : E.j * (4*a^3+27*b^2) = 6912*a^3)
    (g : Glow (a : F) b) : Spill E F := by
  obtain ⟨r,n,x,y⟩ := ratio u v e
  exact Glow.spill (g.scale (Rat.cast_ne_zero.mpr n) (by prism_alg)
    (l.on r) (by exact_mod_cast x) (by exact_mod_cast y))

variable {D : WeierstrassCurve F} [D.IsShortNF] [D.IsElliptic]

omit [CharZero F] [D.IsShortNF] [D.IsElliptic] in
lemma Full.pair (f : Full D) (n : ℕ) [Fact (1 < n)] :
    ∃ P Q : Pt D, P ≠ 0 ∧ Q ≠ 0 ∧ n • P = 0 ∧ n • Q = 0 ∧ P.x ≠ Q.x := by
  obtain ⟨g,h⟩ := f n (Nat.ne_of_gt (lt_trans (by decide : 0 < 1) Fact.out))
  have p : g (1,0) ≠ 0 := fun e => by
    have := congrArg Prod.fst (h (e.trans (map_zero g).symm))
    exact one_ne_zero this
  have q : g (0,1) ≠ 0 := fun e => by
    have := congrArg Prod.snd (h (e.trans (map_zero g).symm))
    exact one_ne_zero this
  have t (z) : n • g z = 0 := by
    have m : n • z = 0 := by ext <;> simp [nsmul_eq_mul]
    rw [← map_nsmul,m,map_zero]
  refine ⟨_,_,p,q,t _,t _,(Pt.x_eq_iff p q).not.mpr ?_⟩
  rintro (e|e)
  · exact one_ne_zero (congrArg Prod.fst (h e))
  rw [← map_neg] at e
  simpa using congrArg Prod.fst (h e)

lemma Full.cube (f : Full D) : ∃ g : F, g^3 = D.j := by
  obtain ⟨P,Q,p,q,s,t,d⟩ := f.pair 3
  obtain ⟨g,e,_⟩ := Coral.embers ⟨_,coral d (flex p s) (flex q t)⟩
  exact ⟨g,e⟩

lemma Full.root (f : Full D) {a b : F} (u : a ≠ 0) (v : b ≠ 0)
    (e : D.j * (4*a^3+27*b^2) = 6912*a^3) :
    ∃ x : F, x^3+a*x+b = 0 := by
  obtain ⟨r,n,h,g⟩ := ratio u v e
  obtain ⟨P,_,p,_,s,_⟩ := f.pair 2
  rw [two_smul,← Pt.dy_eq_zero_iff p] at s
  have y : P.y = 0 := by simpa [Pt.dy] using s
  refine ⟨P.x / r,?_⟩
  have k := seqn p
  rw [y,h,g] at k
  field_simp
  kron_ideal [k]

lemma Full.cubic (f : Full D) (t : Transcendental ℚ D.j)
    (u h b e g : F) (n : u ≠ 0)
    (p : D.j*u = h*b^3) (q : (D.j-1728)*u = e*g^2) :
    ∃ x : F, e*x^3-3*h*b*x+2*h*g = 0 := by
  have j0 : D.j ≠ 0 := fun r => t (by rw [r]; prism_alg)
  have j1 : D.j ≠ 1728 := fun r => t (by rw [r]; prism_alg)
  have nh : h ≠ 0 := by kron_ideal [p,j0,n]
  have ne : e ≠ 0 := by kron_ideal [q,j1,n]
  have A : -3*h*b*e ≠ 0 := by kron_ideal [ne,p,j0,n]
  have B : 2*h*g*e^2 ≠ 0 := by kron_ideal [nh,q,j1,n]
  obtain ⟨x,k⟩ := f.root A B (by kron_ideal [p,q])
  refine ⟨x/e,?_⟩
  field_simp
  kron_ideal [k]
