module
public import OAI.NumberTheory.RankCircuits.EC.Kummer
public import OAI.NumberTheory.RankCircuits.EC.Fiber

/-!
# Starting the Kummer recurrence in characteristic p

Here neither of the sum and difference is known in advance. But
the **unsymmetrized** Kummer tensor is polynomial because the
product of ordinates is. So just split a rank-one matrix over
the polynomial ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC
open Curve Polynomial

namespace Curve

variable {a b : ℤ} {F G : Type*} [Field F] [AddCommGroup G] (E : Curve a b F G)
  {L U V D : F[X]}

lemma rank_one (mon : L.Monic) (e : L*D = U*V) :
    ∃ A B Y T : F[X], A.Monic ∧ Y.Monic ∧ L=A*Y ∧ U=A*T ∧ V=B*Y ∧ D=B*T := by
  classical
  obtain ⟨x,y,h,g,k⟩ := DecompositionMonoid.primal L (show L ∣ U*V from ⟨_,e.symm⟩)
  have kk : x*y ≠ 0 := k ▸ mon.ne_zero
  obtain ⟨T,t⟩ := normalize_dvd_iff.mpr h
  obtain ⟨B,s⟩ := normalize_dvd_iff.mpr g
  have l : L = normalize x * normalize y := by
    rw [←normalize_mul,←k,mon.normalize_eq_self]
  refine ⟨_,B,_,T,monic_normalize (left_ne_zero_of_mul kk),
    monic_normalize (right_ne_zero_of_mul kk),l,t,s.trans (mul_comm ..),?_⟩
  apply mul_left_cancel₀ mon.ne_zero
  rw [e,l,s,t]; ring

lemma rank_tensor [IsAlgClosed F] {f g : G → G} {d}
    (l : Head L d 1) (u : Head U d 0) (v : Head V d 0)
    (ev : ∀ P, P ≠ 0 → E.Tensor (f P) (g P) (L.eval (E.x P)) (U.eval (E.x P))
      (V.eval (E.x P)) (D.eval (E.x P))) :
    ∃ i j A B Y T, E.Represents f A B i ∧ E.Represents g Y T j ∧
      i+j = d ∧ B*T = D := by
  have det : L*D = U*V := E.poly_ext fun P p => by simpa using (ev P p).det
  obtain ⟨A,B,Y,T,ma,my,rfl,rfl,rfl,rfl⟩ := rank_one l.monic det
  simp only [eval_mul] at ev
  have ha := Head.of_monic ma
  have hy := Head.of_monic my
  have dd := l.natDegree one_ne_zero
  rw [natDegree_mul ma.ne_zero my.ne_zero] at dd
  subst d
  rw [mul_comm,add_comm] at u
  exact ⟨_,_,_,_,_,_,⟨ha,v.cancel hy,fun p => (ev _ p).left⟩,
    ⟨hy,u.cancel ha,fun p => (ev _ p).right⟩,rfl,rfl⟩

end Curve

namespace Model.Good

variable {E : Model} {p : Nat.Primes} (h : E.Good p)

lemma frob_represents : h.fiber.Represents h.frob (X^p.val) 1 p.val where
  num := by simpa using (Head.var (F := RF p)).pow p.val
  den := .of_lt (by simpa using p.prop.pos)
  eval {P} hp := by
    simpa [h.frob_x] using Lift.aff h.fiber ((h.frob_zero P).not.mpr hp)

lemma frob_degree : h.fiber.HasDegree h.frob p.val :=
  ⟨map_zero _,_,_,_,rfl,h.frob_represents⟩

lemma ordinate : ∃ W : (RF p)[X], Head W (2*(1+p.val)) 0 ∧ ∀ P, P ≠ 0 →
    W.eval (h.fiber.x P) = 2*h.fiber.y P * h.fiber.y (h.frob P) := by
  obtain ⟨k,hk⟩ := p.prop.odd_of_ne_two (by have := h.1; omega)
  let A : (RF p)[X] := X^3 + C (E.a : RF p)*X + C (E.b : RF p)
  have ad : A.natDegree ≤ 3 := by unfold A; compute_degree!
  have small : (A^(k+1)).natDegree < 2*(1+p.val) :=
    lt_of_le_of_lt (natDegree_pow_le.trans (Nat.mul_le_mul_left _ ad)) (by omega)
  refine ⟨C 2 * A^(k+1), ?_, fun P hp => ?_⟩
  · exact (show Head (C 2 * A^(k+1)) (2*(1+p.val)) 0 by
      simpa using (Head.of_lt small).scale 2)
  · have on : A.eval (h.fiber.x P) = h.fiber.y P^2 := by rw [h.fiber.on hp]; simp [A]
    rw [eval_mul,eval_C,eval_pow,on,←pow_mul,frob_y,
      show 2*(k+1) = 1+p.val by omega,pow_add,pow_one,mul_assoc]

lemma start :
    ∃ i j A B Y T, h.fiber.Represents (fun P => P+h.frob P) A B i ∧
      h.fiber.Represents (fun P => P-h.frob P) Y T j ∧
      i+j = 2*(1+p.val) ∧ B*T = (X-X^p.val)^2 := by
  obtain ⟨W,hw,we⟩ := h.ordinate
  have den : Head (1:(RF p)[X]) 1 0 := .of_lt (by simp)
  have m := kmid_head E.a E.b Head.var den h.frob_represents.num h.frob_represents.den
  have u := m.sub hw
  rw [sub_zero] at u
  have v := m.add hw
  rw [add_zero] at v
  apply h.fiber.rank_tensor (kxx_head E.a E.b Head.var den
    h.frob_represents.num h.frob_represents.den) u v
  intro P hp
  simpa [eval_kxx,eval_kmid,we P hp,frob_x,kss] using
    h.fiber.k_tensor hp ((h.frob_zero P).not.mpr hp)

end Model.Good
end OAI.NumberTheory.RankCircuits.EC
