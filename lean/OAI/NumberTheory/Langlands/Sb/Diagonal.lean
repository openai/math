module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.BiproDefs

/-! Biproduct bookkeeping for dust costs. -/

public section

namespace OAI.NumberTheory.Langlands.Sb

open scoped Ac

variable {C : Ac} [Abel C]

structure Diagonal {A : Ac} (F : AF A C) {ι : Type} [Finite ι]
    (X : ι → A) (p : Sb (F (bipro X))) (q : ∀ i, Sb (F (X i))) : Prop where
  proj (i) : (F.map (bipro.proj X i)).push p ≤ q i
  incl (i) : (F.map (bipro.incl X i)).push (q i) ≤ p

variable [Measured C]

lemma gap_push_sum {X Y : C} (p : Sb X) (q : Sb Y)
    {ι : Type*} (s : Finset ι) (f : ι → Mor X Y) :
    gap ((∑ i ∈ s, f i).push p) q ≤ ∑ i ∈ s, gap ((f i).push p) q := by
  classical
  simp only [Mor.gap_push_eq_rk]
  induction s using Finset.induction with
  | empty => simp
  | insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h,Mor.add_seq,Mor.seq_add]
    exact le_trans (Length.rk_add_le ..) (add_le_add le_rfl ih)

namespace Diagonal
variable {A : Ac} {F : AF A C} {ι : Type} [Finite ι]
variable {X : ι → A} {p p' : Sb (F (bipro X))} {q q' : ∀ i, Sb (F (X i))}

lemma gap_le (h : Diagonal F X p q) (k : Diagonal F X p' q') :
    gap p p' ≤ ∑ᶠ i, gap (q i) (q' i) := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype,← Mor.aid_push p,← F.map_aid,← bipro.total X,F.map_sum]
  refine (gap_push_sum ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [F.map_seq, Mor.seq_push]
  exact (gap_anti_right (k.incl i) _).trans
    ((Mor.gap_push ..).trans (gap_mono_left (h.proj i) _))

lemma dist_le (h : Diagonal F X p q) (k : Diagonal F X p' q') :
    dist p p' ≤ ∑ᶠ i, dist (q i) (q' i) := by
  let := Fintype.ofFinite ι
  have e := add_le_add (h.gap_le k) (k.gap_le h)
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,← Finset.sum_add_distrib] at e
  rw [finsum_eq_sum_of_fintype]
  exact e

end Diagonal
end OAI.NumberTheory.Langlands.Sb
