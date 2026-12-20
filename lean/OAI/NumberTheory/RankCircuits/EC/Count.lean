module
public import OAI.NumberTheory.RankCircuits.EC.Start

/-!
# Degree of identity minus Frobenius
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Model.Good
open Curve Polynomial

variable {E : Model} {p : Nat.Primes} (h : E.Good p)

lemma fixed_set :
    ∃ S : Finset (E.Fiber p), S.card = E.count p ∧ ∀ P, P ∈ S ↔ h.frob P = P := by
  have := h.small.finite
  let := Fintype.ofFinite (E.Small p)
  exact ⟨Finset.univ.map (⟨h.smallMap,h.smallMap_injective⟩ : E.Small p ↪ E.Fiber p),
    by simp [count,Nat.card_eq_fintype_card],
    fun P => by simp [h.smallMap_range]⟩

lemma diff_sq_degree :
    ((X-X^p.val)^2 : (RF p)[X]).natDegree = 2*p.val := by
  rw [natDegree_pow,natDegree_sub_eq_right_of_natDegree_lt,natDegree_X_pow]
  simpa using p.prop.one_lt

lemma diff_sq_ne : ((X-X^p.val)^2 : (RF p)[X]) ≠ 0 := by
  intro e
  have := diff_sq_degree (p := p)
  rw [e,natDegree_zero] at this
  have := p.prop.pos
  omega

lemma diff_sq_mult {x : RF p} (hx : x^p.val = x) :
    rootMultiplicity x ((X-X^p.val)^2) = 2 := by
  have sep : (X-X^p.val : (RF p)[X]).Separable := by
    unfold Separable
    simp [derivative_X_pow]
    exact ⟨0,1,by simp⟩
  have m := rootMultiplicity_le_one_of_separable sep x
  have pos : 0 < rootMultiplicity x (X-X^p.val) :=
    (rootMultiplicity_pos sep.ne_zero).mpr (by simp [IsRoot,hx])
  rw [sq,rootMultiplicity_mul (mul_ne_zero sep.ne_zero sep.ne_zero)]
  omega

lemma start_degree :
    h.fiber.HasDegree (fun P => P-h.frob P) (E.count p) := by
  classical
  obtain ⟨i,j,A,B,Y,T,r,s,d,e⟩ := h.start
  have ne : B*T ≠ 0 := by rw [e]; exact diff_sq_ne
  have nb := left_ne_zero_of_mul ne
  have nt := right_ne_zero_of_mul ne
  have td : T.natDegree + 1 = j := by
    have := diff_sq_degree (p := p)
    rw [←e,natDegree_mul nb nt] at this
    have := r.den.lt nb
    have := s.den.lt nt
    omega
  obtain ⟨S,c,mem⟩ := h.fixed_set
  have roots : T.roots = (S.erase 0).val.map h.fiber.x := by
    apply Multiset.ext.mpr
    intro x
    obtain ⟨P,hp,rfl⟩ := h.fiber.exists_x x
    rw [count_roots,Multiset.count_map,←Finset.filter_val,←Finset.card_def]
    let H := {Q ∈ S.erase 0 | h.fiber.x P = h.fiber.x Q}
    change rootMultiplicity _ T = H.card
    have pos : 0 < rootMultiplicity (h.fiber.x P) T ↔ h.frob P = P := by
      rw [rootMultiplicity_pos nt,IsRoot,(s.eval hp).zero,sub_eq_zero,eq_comm]
    have hm Q : Q ∈ H ↔ h.frob P = P ∧ (Q=P ∨ Q= -P) := by
      unfold H
      rw [ Finset.mem_filter, Finset.mem_erase, mem]

      constructor
      · rintro ⟨⟨q,f⟩,x⟩
        have z := (h.fiber.x_eq_iff q hp).mp x.symm
        refine ⟨?_,z⟩
        rcases z with rfl|rfl <;> simpa using f
      · rintro ⟨f,rfl|rfl⟩ <;> simp [hp,f]
    rcases ne_or_eq (h.frob P) P with n|fix
    · rw [show H = ∅ by ext; simp [hm,n],Finset.card_empty]
      exact Nat.eq_zero_of_not_pos (mt pos.mp n)
    have mt := pos.mpr fix
    have mb : 0 < rootMultiplicity (h.fiber.x P) B ↔ P = -P := by
      rw [rootMultiplicity_pos nb,IsRoot,(r.eval hp).zero,fix,eq_neg_iff_add_eq_zero]
    have sum := diff_sq_mult ((h.frob_fixed P).mp fix).1
    rw [←e,rootMultiplicity_mul ne] at sum
    rw [show H = {P,-P} by ext; simp [hm,fix]]
    rcases eq_or_ne P (-P) with z|z
    · have := mb.mpr z
      rw [←z]; simp; omega
    · have := mb.not.mpr z
      rw [Finset.card_pair z]; omega
  have deg : j = E.count p := by
    rw [←td,(IsAlgClosed.splits T).natDegree_eq_card_roots,roots, Multiset.card_map,
      ← Finset.card_def, Finset.card_erase_add_one ((mem 0).mpr (map_zero _)),c]
  exact ⟨by simp,_,_,_,by rw [deg],s⟩

end OAI.NumberTheory.RankCircuits.EC.Model.Good
