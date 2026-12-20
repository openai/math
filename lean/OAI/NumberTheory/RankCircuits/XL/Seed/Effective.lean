module

public import OAI.NumberTheory.RankCircuits.XL.Seed.DNorm
public import OAI.NumberTheory.RankCircuits.XL.Seed.Near

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

/-! Finite shelves of effective divisors. -/

variable {K : Type} [Field K] [NumberField K]


abbrev deg (K : Type) [Field K] [NumberField K] := Module.finrank ℚ K
lemma deg_pos (K : Type) [Field K] [NumberField K] : 0 < deg K := Module.finrank_pos

namespace D

variable {I J : D K} {p : Nat.Primes}

lemma size_dvd (hi : 0 ≤ I) (h : I ≤ J) : I.size ∣ J.size :=
  ⟨_,by simpa using size_add hi (sub_nonneg.mpr h)⟩

lemma size_le (hi : 0 ≤ I) (h : I ≤ J) : I.size ≤ J.size :=
  Nat.le_of_dvd (size_pos (hi.trans h)) (size_dvd hi h)

lemma size_one (h : 0 ≤ I) (e : I.size = 1) : I = 0 := by
  ext v
  refine zero_off h (fun hv ↦ ?_)
  have := size_le v.atom_nn (v.atom_le h |>.mpr (mem_bad.mp hv))
  rw [size_atom,e] at this
  exact v.one_lt_q.not_ge this

lemma no_dvd (h : 0 ≤ I) (a : Away (above K p) I) : ¬ p.val ∣ I.size := by
  suffices M : 0 ≤ I ∧ ¬ p.val ∣ I.size by exact M.2
  refine pos_ind (motive := fun J ↦ 0 ≤ J ∧ ¬ p.val ∣ J.size) h
    ⟨le_rfl,by rw [size_zero]; exact p.prop.not_dvd_one⟩ ?_ ?_
  · rintro _ _ ⟨h,i⟩ ⟨g,j⟩
    exact ⟨add_nonneg h g,by rw [size_add h g,p.prop.dvd_mul]; exact not_or.mpr ⟨i,j⟩⟩
  · intro v hv
    refine ⟨v.atom_nn, fun d ↦ a.notMem hv (mem_above.mpr (Subtype.ext ?_))⟩
    rw [size_atom,v.q_eq] at d
    exact ((Nat.prime_dvd_prime_iff_eq p.prop v.p.prop).mp (p.prop.dvd_of_dvd_pow d)).symm

lemma peel (h : 0 ≤ I) (d : p.val ∣ I.size) :
    ∃ v ∈ above K p, ∃ J ≥ 0, J.size = I.size / v.q ∧ I = v.atom + J := by
  have : ¬ Away (above K p) I := fun a ↦ no_dvd h a d
  unfold Away at this
  push Not at this
  obtain ⟨v,hv,ne⟩ := this
  have hj := sub_nonneg.mpr ((v.atom_le h).mpr
    (show 0 < I v from (h v).lt_of_ne' ne))
  refine ⟨v,hv,_,hj,?_,by abel⟩
  have e := size_add v.atom_nn hj
  rw [add_sub_cancel,size_atom] at e
  rw [e,Nat.mul_div_cancel_left _ v.q_pos]

lemma shelf_finite (n : ℕ) : {I : D K | 0 ≤ I ∧ I.size = n}.Finite := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · exact Set.finite_empty.subset (fun I ⟨h,e⟩ ↦ ((size_pos h).ne' e).elim)
    by_cases e : n = 1
    · subst n
      exact (Set.finite_singleton 0).subset (fun I ⟨h,e⟩ ↦ size_one h e)
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd e
    exact (Set.Finite.biUnion (above K ⟨p,hp⟩).finite_toSet (fun v _ ↦
      (ih (n/v.q) (Nat.div_lt_self hn v.one_lt_q)).image (v.atom + ·))).subset (by
        rintro I ⟨h,rfl⟩
        obtain ⟨v,hv,J,hj,eq,e'⟩ := peel (p := ⟨p,hp⟩) h d
        exact Set.mem_iUnion₂.mpr ⟨v,hv,J,⟨hj,eq⟩,e'.symm⟩)

def shelf (K : Type) [Field K] [NumberField K] (n : ℕ) : Finset (D K) :=
  (shelf_finite n).toFinset

@[simp] lemma mem_shelf {n : ℕ} : I ∈ shelf K n ↔ 0 ≤ I ∧ I.size = n := by simp [shelf]

@[simp] lemma shelf_zero : shelf K 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ h ↦
    (size_pos (mem_shelf.mp h).1).ne' (mem_shelf.mp h).2

@[simp] lemma shelf_one : shelf K 1 = {0} := by
  ext; rw [mem_shelf,Finset.mem_singleton]
  exact ⟨fun h ↦ size_one h.1 h.2, by rintro rfl; simp⟩

lemma divisor_nat_nn (n : ℕ) : 0 ≤ divisor (n : K) := by
  simpa using divisor_int (n : 𝓞 K)

lemma size_nat {n : ℕ} (hn : 0 < n) : size (divisor (n : K)) = n ^ deg K := by
  have e := norm_divisor (Units.mk0 (n : K) (Nat.cast_ne_zero.mpr hn.ne'))
  rw [Units.val_mk0, Algebra.norm_natCast, abs_of_pos (by positivity)] at e
  exact Nat.cast_injective (R := ℚ) (by rw [cast_size (divisor_nat_nn _),e,Nat.cast_pow])

lemma size_sum {α : Type*} (t : Finset α) (f : α → D K) (h : ∀ a, 0 ≤ f a) :
    size (∑ a ∈ t, f a) = ∏ a ∈ t, (f a).size := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha,size_add (h _) (Finset.sum_nonneg (fun _ _ ↦ h _)),
      ih,Finset.prod_insert ha]

end D

lemma degree_bound (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    ∑ v ∈ above K p, v.f ≤ deg K := by
  have le : ∑ v ∈ above K p, v.atom ≤ divisor (p.val : K) := by
    intro v
    simp only [Finsupp.finsetSum_apply,V.atom_apply,Finset.sum_ite_eq',mem_above]
    split
    · subst p
      exact v.ord_p_pos
    exact D.divisor_nat_nn _ v
  have := D.size_le (Finset.sum_nonneg (fun v _ ↦ V.atom_nn v)) le
  rw [D.size_sum _ _ V.atom_nn,D.size_nat p.prop.pos] at this
  rw [← pow_le_pow_iff_right₀ p.prop.one_lt, ← Finset.prod_pow_eq_pow_sum]
  exact le_trans (le_of_eq (Finset.prod_congr rfl (fun v hv ↦ by
    rw [D.size_atom,v.q_eq,mem_above.mp hv]))) this
