module

public import OAI.NumberTheory.RankCircuits.XL.EC.Coral
public import OAI.NumberTheory.RankCircuits.XL.EC.Pool
import Mathlib.Data.Rat.Cast.Lemmas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

def Jasper (j : ℚ) : Prop :=
  j = -121945/32 ∨ j = 46969655/32768 ∨ j = -349938025/8 ∨ j = -25/2

variable {K : Type} [Field K]

lemma whirlScale {a b r a' b' : K} (a0 : a' = a*r^2) (b0 : b' = b*r^3) (n : r ≠ 0)
    (g : Gyre a b) : Nonempty (Gyre a' b') := by
  subst a' b'
  refine ⟨⟨g.s*r,g.p*r^2,?_,?_,?_⟩⟩
  · kron_ideal [n,g.apart]
  · linear_combination r^3 * g.rel
  · linear_combination r^4 * g.rel'

namespace Jasper

def A4 (a : K) := 2*a-a^2/3
def A6 (a : K) := a-2*a^2/3+2*a^3/27

structure Route (a s p v : K) : Prop where
  a0 : a ≠ 0
  a1 : 4*a ≠ 27
  unit : p ≠ 0
  ratio : s^2 = p*v
  rel : 4*a = -5*p^2+p*s^2-6*p*s+s^3
  key : (5-v)*p+(11-2*v)*s-v^2+5*v+5 = 0

variable [CharZero K]

lemma launch (a : K) (h : a ≠ 0) (k : 4*a ≠ 27) (g : Gyre (A4 a) (A6 a)) :
    ∃ s p v, Route a s p v := by
  obtain ⟨x,y,ne,rel,f⟩ := g
  unfold A4 A6 at rel f
  obtain ⟨s,rfl⟩ : ∃ s, x = s+2*a/3 := ⟨_,(sub_add_cancel x _).symm⟩
  obtain ⟨p,rfl⟩ : ∃ p, y = p+(s*a/3+a^2/9) := ⟨_,(sub_add_cancel y _).symm⟩
  have n : p ≠ 0 := by kron_field [h,rel,f]
  let v := s^2/p
  have ratio : s^2 = p*v := (mul_div_cancel₀ _ n).symm
  refine ⟨s,p,v,h,k,n,ratio,?_,?_⟩
  · kron_field [rel,f]
  · kron_field [rel,f,ratio,n]

variable {a s p v : K}

lemma Route.bank (r : Route a s p v) (b : Bank (-4*v)) :
    4*a = -5 ∨ 128*a = 135 ∨ 8*a = -675 ∨ 4*a = 25 := by
  obtain ⟨h,k,n,i,j,u⟩ := r
  rcases b with e|e|e|e|e
  · right; left; kron_ideal [i,j,u,e,h,k,n]
  · right; right; right; kron_ideal [i,j,u,e,h,k,n]
  · exfalso; kron_ideal [i,j,u,e,h,k,n]
  · left; kron_ideal [i,j,u,e,h,k,n]
  · right; right; left; kron_ideal [i,j,u,e,h,k,n]

lemma Route.stranded (G : Gold K) (fixed : G.turn a = a) (r : Route a s p v) :
    ¬ Isle (-4*v) := by
  rintro ⟨d,root,e⟩
  have q :
      8*a = -27*(1+d) ∨ 8*a = 3375+1485*d ∨ a = -1080-486*d := by
    obtain ⟨h,k,n,i,j,u⟩ := r
    rcases e with e|e
    · left; kron_ideal [i,j,u,root,e,h,k,n]
    · right; kron_ideal [i,j,u,root,e,h,k,n]
  rcases q with z|z|z <;>
    have t := congrArg G.turn z <;>
    simp only [map_mul,map_add,map_neg,map_ofNat,map_one,map_sub,G.flipRoot root,fixed] at t <;>
    kron_ideal [z,t,root]

lemma glimpse [LowTide] (G : Gold K) (a : K) (n : a ≠ 0) (k : 4*a ≠ 27)
    (fix : G.turn a = a) (g : Gyre (A4 a) (A6 a)) :
    4*a = -5 ∨ 128*a = 135 ∨ 8*a = -675 ∨ 4*a = 25 := by
  obtain ⟨s,p,v,r⟩ := launch a n k g
  have c := LowTide.pool G (-4*v) (4 * (2*(5-v)*s+(11-2*v)*v))
    (by kron_ideal [r.ratio,r.key])
  exact r.bank (c.resolve_right (r.stranded G fix))

lemma model {E : WeierstrassCurve K} [E.IsShortNF] [E.IsElliptic]
    (j : E.j ≠ 0) {x : K} (h : psi E.a₄ E.a₆ x = 0) :
    ∃ a r, a ≠ 0 ∧ 4*a ≠ 27 ∧ r ≠ 0 ∧
      A4 a = E.a₄*r^2 ∧ A6 a = E.a₆*r^3 ∧
      E.j * (4*a-27) = 256*a*(a-6)^3 := by
  unfold psi at h
  have ha := short_ja.not.mp j
  have nx : x ≠ 0 := by kron_ideal [ha,h]
  have ne : 3*x^2+E.a₄ ≠ 0 := by kron_ideal [nx,h,short_nd E]
  let r := 6*x/(3*x^2+E.a₄)
  have nr : r ≠ 0 := by dsimp [r]; kron_field [nx,ne]
  let a := 3*x*r
  have e4 : A4 a = E.a₄*r^2 := by dsimp [A4,a,r]; kron_field [ne]
  have e6 : A6 a = E.a₆*r^3 := by dsimp [A6,a,r]; kron_field [ne,h]
  have g : 4*A4 a^3 + 27*A6 a^2 ≠ 0 := by
    rw [e4,e6]; kron_ideal [nr,short_nd E]
  have gj : E.j*(4*A4 a^3 + 27*A6 a^2) = 6912*A4 a^3 := by
    rw [e4,e6]; kron_ideal [short_j E]
  unfold A4 A6 at g gj
  refine ⟨a,r,?_,?_,nr,e4,e6,?_⟩
  · kron_field [g]
  · kron_field [g]
  · kron_field [g,gj]

theorem classify [LowTide] {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic]
    (j : E.j ≠ 0) (rich : Rich E.a₄ E.a₆)
    {x} (h : psi E.a₄ E.a₆ x = 0) : Jasper E.j := by
  obtain ⟨a,r,n,k,nr,e4,e6,e⟩ := model j h
  obtain ⟨L,_,_,⟨G⟩,⟨g⟩⟩ := rich
  obtain ⟨z⟩ : Nonempty (Gyre (A4 (a : L)) (A6 (a : L))) :=
    whirlScale (r := (r : L))
      (by simpa [A4, Rat.cast_pow] using congrArg (fun x : ℚ => (x : L)) e4)
      (by simpa [A6, Rat.cast_pow] using congrArg (fun x : ℚ => (x : L)) e6)
      (by exact_mod_cast nr) g
  have : 4*a = -5 ∨ 128*a = 135 ∨ 8*a = -675 ∨ 4*a = 25 := by
    exact_mod_cast glimpse G a (by exact_mod_cast n) (by exact_mod_cast k) (map_ratCast ..) z
  unfold Jasper
  rcases this with b|b|b|b <;> kron_field [e,b]

end Jasper
