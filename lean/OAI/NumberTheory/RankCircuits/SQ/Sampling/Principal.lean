module
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

public import OAI.NumberTheory.RankCircuits.SQ.Sampling.Reduced
public import OAI.NumberTheory.RankCircuits.SQ.Units

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Sampling

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {A : Type*} [CommRing A]

private theorem nildepth [Finite A] (r : A) (nil : r ∈ nilradical A)
    (m : ℕ) (bound : Nat.card A ≤ 2^m) : r^m = 0 := by
  classical
  let := Fintype.ofFinite A
  let J (j : ℕ) := Ideal.span {r^j}
  have step (j : ℕ) (ne : r^j ≠ 0) :
      2 * Nat.card (J (j+1)) ≤ Nat.card (J j) := by
    have le : J (j+1) ≤ J j := Ideal.span_singleton_le_span_singleton.mpr ⟨r,pow_succ _ _⟩
    have out : r^j ∉ J (j+1) := by
      intro hx
      obtain ⟨b,e⟩ := Ideal.mem_span_singleton.mp hx
      rw [pow_succ,mul_assoc] at e
      have unit := (mem_nilradical.mp (Ideal.mul_mem_right b _ nil)).isUnit_one_sub
      exact ne (unit.mul_left_cancel (by linear_combination e))
    have lt : Nat.card (J (j+1)) < Nat.card (J j) := by
      simp only [Nat.card_eq_fintype_card]
      refine Fintype.card_lt_of_injective_of_notMem (Set.inclusion le)
        (Set.inclusion_injective le)
        (b := ⟨r^j,Ideal.mem_span_singleton.mpr dvd_rfl⟩) ?_
      rintro ⟨⟨x,h⟩,e⟩
      cases e
      exact out h
    have dv : Nat.card (J (j+1)) ∣ Nat.card (J j) :=
      AddSubgroup.card_dvd_of_le (show (J (j+1)).toAddSubgroup ≤ (J j).toAddSubgroup from le)
    have q := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub dv dvd_rfl)
    omega
  by_contra ne
  have grow (j : ℕ) (nz : r^j ≠ 0) :
      2^j * Nat.card (J j) ≤ Nat.card A := by
    induction j with
    | zero => rw [pow_zero,one_mul]; exact Nat.card_le_card_of_injective _ Subtype.val_injective
    | succ j ih =>
      have old : r^j ≠ 0 := by intro h; exact nz (by rw [pow_succ,h,zero_mul])
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ (step j old)).trans (ih old)
  have final : 2 ≤ Nat.card (J m) :=
    (by have : 0 < Nat.card (J (m+1)) := Nat.card_pos; have := step m ne; omega)
  exact (not_lt_of_ge ((grow m ne).trans bound)) (by nlinarith [pow_pos (show 0 < 2 by decide) m])

theorem principal_full [Finite A] [IsPrincipalIdealRing A] (k : ℕ)
    (bound : Nat.card A ≤ 2 ^ (2^k)) :
    ∃ l : List A, l.length = 4*k ∧ Full l := by
  let N := nilradical A
  let r := Submodule.IsPrincipal.generator N
  have span : Ideal.span {r} = N := Submodule.IsPrincipal.span_singleton_generator N
  have nil : r ∈ N := span ▸ Ideal.mem_span_singleton.mpr dvd_rfl
  let f := Ideal.Quotient.mk N
  have sur : Function.Surjective f := Ideal.Quotient.mk_surjective
  have : IsReduced (A ⧸ nilradical A) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have := Finite.of_surjective f sur
  obtain ⟨l,len,h⟩ := reduced_full (A ⧸ nilradical A) k
    ((Nat.card_le_card_of_surjective f sur).trans bound)
  have stage (j : ℕ) :
      ∃ d : List A, d.length = 3*k + j ∧
        ∀ x, ∃ y ∈ bits 1 d, r^(2^j) ∣ x - y := by
    induction j with
    | zero =>
      obtain ⟨d,e,a⟩ := lift_cover f sur h
      refine ⟨d,by omega, fun x => ?_⟩
      obtain ⟨y,p,t⟩ := a (f x)
      exact ⟨_,p,by rw [pow_zero,pow_one, ← Ideal.mem_span_singleton,span]; exact Ideal.Quotient.eq.mp t.symm⟩
    | succ j ih =>
      obtain ⟨d,e,a⟩ := ih
      refine ⟨r^(2^j) :: d, by simp [e,Nat.add_assoc],fun x => ?_⟩
      obtain ⟨_,p,u,g⟩ := a x
      obtain ⟨_,q,v,t⟩ := a u
      rw [bits,pow_succ,pow_mul]
      exact ⟨_,⟨_,p,_,q,rfl⟩,v, by linear_combination g + r^(2^j) * t⟩
  obtain ⟨d,e,a⟩ := stage k
  refine ⟨d,by omega,fun x => ?_⟩
  obtain ⟨y,p,t⟩ := a x
  rw [nildepth r nil _ bound,zero_dvd_iff,sub_eq_zero] at t
  exact t.symm ▸ p

private theorem to_units [Finite A] (two : IsUnit (2:A)) (l : List A) :
    ∃ d : List Aˣ, d.length = 2*l.length ∧ bits 1 l ⊆ bits 1 (d.map Units.val) := by
  induction l with
  | nil => exact ⟨[],rfl,fun _ h => h⟩
  | cons a l ih =>
    obtain ⟨d,len,h⟩ := ih
    obtain ⟨u,v,e⟩ := two_units two a
    refine ⟨u::v::d, by simp [len]; omega, ?_⟩
    rw [bits,List.map_cons,List.map_cons,bits,bits]
    rintro _ ⟨y,p,z,q,rfl⟩
    exact ⟨_,⟨_,h p,_,h q,rfl⟩,z,⟨_,h q,_,bits_zero _ _,by simp⟩, by rw [← e]; ring⟩

theorem unit_full [Finite A] [IsPrincipalIdealRing A] (two : IsUnit (2:A)) (k : ℕ)
    (bound : Nat.card A ≤ 2 ^ (2^k)) :
    ∃ l : List Aˣ, l.length = 8*k ∧ Full (l.map Units.val) := by
  obtain ⟨b,e,p⟩ := principal_full k bound
  obtain ⟨l,g,h⟩ := to_units two b
  exact ⟨_,by omega,fun x => h (p x)⟩

end OAI.NumberTheory.RankCircuits.SQ.Sampling
