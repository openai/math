module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Grade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

variable {a b c : Multiset (Option ι)} {z v : H}

/-- Degree-d multisets. -/
lemma palette_finite [Finite ι] (d : ℕ) : {s : Multiset ι | s.card = d}.Finite := by
  classical
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective (β := ι → Fin (d+1)) (fun s i => ⟨s.1.count i, ?_⟩) ?_
  · exact Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans s.2.le)
  · intro s t e
    exact Subtype.ext (Multiset.ext' (fun i => congrArg Fin.val (congrFun e i)))

/-- A spark for a means: cool to degree |a| + 1 and only
the symbol at a can be nonzero in degree |a|. -/
structure Spark (D : ι → End ℤ_[p] H) (a : Multiset (Option ι)) (x : H) : Prop where
  cool : Cool D (a.card+1) x
  other : ∀ ⦃b : Multiset (Option ι)⦄, b.card = a.card → b ≠ a → ink D b x = 0

lemma Spark.lower (hx : Spark D (a+b) x) (gr : Grade D) :
    Spark D a (ink D b x) := by
  constructor
  · exact (hx.cool.tint b).mono (by rw [Multiset.card_add]; omega)
  · intro c hc hne
    rw [gr.fuse hx.cool c b (by rw [Multiset.card_add, hc])]
    exact hx.other (by simp [hc]) (by simpa using hne)

lemma Spark.dim_of_same (hx : Spark D a x) (hy : Spark D a y) (gr : Grade D)
    (e : ink D a x = ink D a y) : Cool D a.card (x-y) := by
  apply gr.match_ink hx.cool hy.cool
  intro b hb
  by_cases h : b = a
  · exact h ▸ e
  · rw [hx.other hb h, hy.other hb h]

lemma spark_interp [Finite ι] (f : Multiset (Option ι) → H)
    (hf : ∀ a : Multiset (Option ι), a.card = d → f a ≠ 0 →
      ∃ x ∈ N, Spark D a x ∧ ink D a x = f a) :
    ∃ x ∈ N, Cool D (d+1) x ∧ ∀ a : Multiset (Option ι), a.card = d → ink D a x = f a := by
  classical
  let s := (palette_finite (ι := Option ι) d).toFinset.filter (fun a => f a ≠ 0)
  have hs (a) : a ∈ s ↔ a.card = d ∧ f a ≠ 0 := by simp [s]
  choose! x xN hx ex using show ∀ a ∈ s, ∃ x ∈ N, Spark D a x ∧ ink D a x = f a from
    fun a ha => hf a ((hs a).mp ha).1 ((hs a).mp ha).2
  refine ⟨∑ a ∈ s, x a, N.sum_mem xN, Cool.sum ?_, ?_⟩
  · intro a ha; rw [← ((hs a).mp ha).1]; exact (hx a ha).cool
  · intro a ha
    rw [map_sum]
    have z (b) (hb : b ∈ s) (hne : b ≠ a) : ink D a (x b) = 0 :=
      (hx b hb).other (by rw [ha, ((hs b).mp hb).1]) (Ne.symm hne)
    by_cases hf : f a = 0
    · rw [hf]
      exact Finset.sum_eq_zero fun b hb =>
        z b hb (by rintro rfl; exact ((hs b).mp hb).2 hf)
    · have hm := (hs a).mpr ⟨ha, hf⟩
      rw [Finset.sum_eq_single_of_mem a hm z]
      exact ex a hm

/-- Full leading jets in degrees < n. -/
def Fire (D : ι → End ℤ_[p] H) (n : ℕ) (M : Submodule ℤ_[p] H) : Prop :=
  ∀ a : Multiset (Option ι), a.card < n →
    ∀ x ∈ M, Cool D 1 x → ∃ y ∈ M, Spark D a y ∧ ink D a y = x

end OAI.NumberTheory.RankCircuits.XL.Iw
