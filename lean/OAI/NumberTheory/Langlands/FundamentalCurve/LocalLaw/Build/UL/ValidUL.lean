module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.UL.WindowUL

/-!
# Comparison passes to ultralimits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

namespace UL

open Filter Finset
variable {N : Type} {L : N → Type} [∀ n, Lattice (L n)] [∀ n, Ranked (L n)] [∀ n, Window (L n)]
  {u : Ultrafilter N} {o : ∀ n, L n}

theorem clip_pow (F : ∀ n, Clip (L n)) (m : ℕ) :
    clip u o (fun n => F n ^ m) = (clip u o F)^m := by
  induction m with
  | zero => simpa using (clip_one (u := u) (o := o))
  | succ m ih => simp only [pow_succ,clip_mul,ih]

theorem clip_list {I} (F : ∀ n, I → Clip (L n)) (l : List I) :
    clip u o (fun n => (l.map (F n)).prod) =
      (l.map (fun i => clip u o fun n => F n i)).prod := by
  induction l with
  | nil => exact clip_one
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,clip_mul,ih]

/-- Adjust a representative to lie below each of finitely many upper bounds. -/
theorem lower {I} {x : Space u o} {y : I → Space u o} {Y : I → ∀ n, L n}
    (hy : ∀ i, Obs (y i) (Y i)) (h : ∀ i, x ≤ y i) (S : Finset I) :
    ∃ X, Obs x X ∧ ∀ i ∈ S, ∀ n, X n ≤ Y i n := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using x.obs
  | insert i S _ ih =>
    obtain ⟨X,hx,k⟩ := ih

    refine ⟨(fun n => X n ⊓ Y i n), ?_, ?_⟩
    · simpa [inf_eq_left.mpr (h i)] using hx.inf (hy i)
    · intro j hj n
      rcases mem_insert.mp hj with rfl|g
      · exact inf_le_right
      · exact inf_le_left.trans (k j g n)

theorem same {F G : ∀ n, Clip (L n)} (h : ∀ n, Same (o n) (F n) (G n)) :
    Same (base u o) (clip u o F) (clip u o G) :=
  fun y => ((obs_base u o).pre (rep y) F).eq ((obs_base u o).pre (rep y) G)
    fun n => h n _

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] {I : Type} {A : ∀ n, Label D I → Clip (L n)}

theorem valid (u : Ultrafilter N) (v : ∀ n, Valid (o n) (A n)) :
    Valid (base u o) (fun p => clip u o fun n => A n p) where
  stationary p := stationary fun n => (v n).stationary p
  commute p q := by
    unfold Commute SemiconjBy
    rw [← clip_mul,← clip_mul]
    exact congrArg (clip u o) (funext fun n => ((v n).commute p q).eq)
  mono p q hi hj hf y := ((obs_base u o).pre (rep y) _).mono
    ((obs_base u o).pre (rep y) _) fun n => (v n).mono _ _ hi hj hf _
  zero p hf := by rw [← clip_one]; exact same fun n => (v n).zero p hf
  rev p := same fun n => (v n).rev p
  add _ _ _ _ _ _ _ := by
    rw [← clip_mul]
    exact same fun n => (v n).add _ _ _ _ _ _ _

  triangle p q r hi hj hk h m y x k := by
    simp only [← clip_pow, ← clip_mul] at k ⊢
    obtain ⟨X,hx,e⟩ := lower (fun _ => (obs_base u o).pre (rep y) _) k univ
    exact hx.mono ((obs_base u o).pre (rep y) _) fun n =>
      (v n).triangle p q r hi hj hk h m _ _ (fun l => e l (mem_univ _) n)

end UL
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
