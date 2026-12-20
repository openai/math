module
public import OAI.NumberTheory.RankCircuits.EC.Hasse

/-!
# Integral lifts of the Kummer polynomials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Curve Polynomial

namespace Model.Good

variable {E : Model} {p : Nat.Primes} (h : E.Good p)

lemma frob_surjective : Function.Surjective h.frob := by
  intro P
  apply (h.fiber.mem_range ..).mpr
  exact ⟨IsAlgClosed.exists_pow_nat_eq _ p.prop.pos,
    IsAlgClosed.exists_pow_nat_eq _ p.prop.pos⟩

lemma lift_frob {P x s} (l : h.fiber.Lift P x s) :
    h.fiber.Lift (h.frob P) (x^p.val) (s^p.val) := by
  rcases eq_or_ne P 0 with rfl|hp
  · have z := l.zero.mpr rfl
    rw [z,map_zero,zero_pow p.prop.ne_zero]
    exact Lift.inf (pow_ne_zero _ (l.nz z))
  rw [l.x hp,mul_pow,←frob_x]
  exact Lift.rat ((h.frob_zero _).not.mpr hp) (pow_ne_zero _ (l.zero.not.mpr hp))

lemma represents_fixed {f A B d} (r : h.fiber.Represents f A B d)
    (comm : ∀ P, f (h.frob P) = h.frob (f P)) :
    A.map (frobenius _ p.val) = A ∧ B.map (frobenius _ p.val) = B := by
  let F := frobenius (RF p) p.val
  refine Represents.unique (d := d) ⟨by simpa using r.num.map F,
    by simpa using r.den.map F,?_⟩ r
  intro P hp
  obtain ⟨Q,rfl⟩ := h.frob_surjective P
  have x : h.fiber.x (h.frob Q) = F (h.fiber.x Q) := h.frob_x Q
  rw [comm,x,eval_map_apply F,eval_map_apply F]
  exact h.lift_frob (r.eval ((h.frob_zero Q).not.mp hp))

lemma integral_poly {A : (RF p)[X]} (e : A.map (frobenius _ p.val) = A) :
    ∃ L : ℤ[X], L.map (Int.castRingHom _) = A ∧ L.natDegree = A.natDegree := by
  apply exists_natDegree_eq_of_mem_lifts
  rw [lifts_iff_coeff_lifts]
  intro n
  obtain ⟨c,hc⟩ := RF.pow_fixed.mp
    ((coeff_map (frobenius _ p.val) n).symm.trans (congr_arg (fun f => coeff f n) e))
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective c
  rw [map_intCast] at hc
  exact ⟨z,hc⟩

theorem rep_int (r m : ℤ) :
    let d := (r^2 + E.tr p*r*m + p.val*m^2).toNat
    ∃ A B : ℤ[X], A.natDegree ≤ d ∧ B.natDegree ≤ d ∧
      h.fiber.Represents (fun P => r • P + m • h.frob P)
        (A.map (Int.castRingHom _)) (B.map (Int.castRingHom _)) d := by
  obtain ⟨-,A,B,d,e,q⟩ := h.degree r m
  obtain ⟨a,b⟩ := h.represents_fixed q (by simp)
  obtain ⟨L,hl,dl⟩ := integral_poly a
  obtain ⟨M,hm,dm⟩ := integral_poly b
  rw [e,Int.toNat_natCast]
  exact ⟨L,M,dl.trans_le q.num.le,dm.trans_le q.den.le, by rwa [hl,hm]⟩

end Model.Good

lemma Red.eval {p : Nat.Primes} {e : ℂ ≃+* Cp p} {x y} (h : Red e x y) (A : ℤ[X]) :
    Red e ((A.map (Int.castRingHom _)).eval x) ((A.map (Int.castRingHom _)).eval y) := by
  induction A using Polynomial.induction_on' with
  | add A B i j => simpa using i.add j
  | monomial n z =>
    simpa using (Red.int e z).mul (h.pow n)

end OAI.NumberTheory.RankCircuits.EC
