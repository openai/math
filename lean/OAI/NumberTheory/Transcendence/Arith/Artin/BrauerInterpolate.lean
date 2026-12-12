module

public import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Interpolation with integral coefficients

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {k : Type} [Field k]

namespace Artin.Brauer

/-- Unit criterion. An additive subgroup closed under products contains 1
if for each prime p one can manufacture a natural number prime to p
as a finite linear combination with integral (over ℤ) coefficients. -/
theorem one_mem_of_relations (T : AddSubgroup k)
    (hT : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T)
    (h : ∀ p : ℕ, p.Prime →
      ∃ (c : ℕ) (ι : Type) (_ : Fintype ι) (r t : ι → k),
        ¬p ∣ c ∧ (∀ i, IsIntegral ℤ (r i)) ∧ (∀ i, t i ∈ T) ∧
        (c : k) = ∑ i, r i * t i) : 1 ∈ T := by
  by_contra hn
  let R : Subring k := {
    carrier := {x | ∀ t ∈ T, x * t ∈ T}
    zero_mem' t _ := by rw [zero_mul]; exact T.zero_mem
    one_mem' t ht := by rwa [one_mul]
    add_mem' ha hb t ht := by rw [add_mul]; exact T.add_mem (ha _ ht) (hb _ ht)
    neg_mem' ha t ht := by rw [neg_mul]; exact T.neg_mem (ha _ ht)
    mul_mem' ha hb t ht := by rw [mul_assoc]; exact ha _ (hb _ ht) }
  let I : Ideal R := {
    carrier := {a | (a:k) ∈ T}
    zero_mem' := T.zero_mem
    add_mem' := T.add_mem
    smul_mem' x y hy := x.prop _ hy }
  obtain ⟨M,hM,hle⟩ := I.exists_le_maximal (mt (I.eq_top_iff_one).mp hn)
  let B := integralClosure R k
  obtain ⟨Q,hQ,e⟩ := M.exists_ideal_over_maximal_of_isIntegral (S := B)
    (by
      intro x hx
      have he : x = 0 := Subtype.ext (congrArg B.val (show algebraMap R B x = 0 from hx))
      exact he.symm ▸ M.zero_mem)
  rw [← e] at hle
  obtain ⟨p,hp,hd⟩ : ∃ p : ℕ, p.Prime ∧ ∀ c : ℕ, (c : B ⧸ Q) = 0 → p ∣ c := by
    rcases CharP.exists' (B ⧸ Q) with hc|⟨p,hp,hc⟩
    · exact ⟨2,Nat.prime_two,fun _ he => (Nat.cast_eq_zero.mp he).symm ▸ dvd_zero _⟩
    · exact ⟨p,hp.out,fun c => (CharP.cast_eq_zero_iff _ p c).mp⟩
  obtain ⟨c,ι,_,r,t,hc,hr,ht,hct⟩ := h p hp
  apply hc (hd c _)
  rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
  let r' (i : ι) : B := ⟨r i, (hr i).tower_top⟩
  let t' (i : ι) : R := ⟨t i, hT _ (ht i)⟩
  have eq : (c : B) = ∑ i, r' i * algebraMap R B (t' i) := by
    apply (show Function.Injective B.val from Subtype.val_injective)
    rw [map_natCast, map_sum]
    exact hct
  rw [eq]
  exact Q.sum_mem fun i _ => Q.mul_mem_left _ (hle (show t' i ∈ I from ht i))

theorem one_mem_of_eval {G : Type} [Finite G] (S : AddSubgroup (G → k))
    (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (h : ∀ g, 1 ∈ S.map (Pi.evalAddMonoidHom _ g)) : 1 ∈ S := by
  classical
  have aux (s : Finset G) : ∃ a ∈ S, ∀ g ∈ s, a g = 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,S.zero_mem,by simp⟩
    | insert g _ _ ih =>
      obtain ⟨a,ha,e⟩ := ih
      obtain ⟨b,hb,hb1⟩ := h g
      change b g = 1 at hb1
      refine ⟨a + b - a * b, S.sub_mem (S.add_mem ha hb) (hS a ha b hb), fun x hx => ?_⟩
      change a x + b x - a x * b x = 1
      rcases Finset.mem_insert.mp hx with rfl|h'
      · rw [hb1, mul_one, add_sub_cancel_left]
      · rw [e _ h', one_mul, add_sub_cancel_right]
  let := Fintype.ofFinite G
  obtain ⟨a,ha,e⟩ := aux Finset.univ
  exact (show a = 1 from funext fun g => e g (Finset.mem_univ _)) ▸ ha

end Artin.Brauer

end OAI.NumberTheory.Transcendence
