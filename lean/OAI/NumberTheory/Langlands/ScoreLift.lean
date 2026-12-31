module

public import OAI.NumberTheory.Langlands.ScoreLimit
import Mathlib.Data.Rat.Encodable

/-!
# Bounded score lifting

In the surjective case any bounded score on the limit lattice arises, with the same bounds.

Shortcut avoiding a separate finite approximation step and diagonalization: the antitone
family of rational levels can be *simultaneously* lifted. Through any surjective lattice
homomorphism an antitone family over a countable preorder can be lifted keeping the order
constraints. Start with arbitrary lifts and sweep once through the indices, enforcing all
inequalities at the given index and preserving already-correct inequalities.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Classical

section

variable {J L M : Type*} [Preorder J] [Lattice L] [Lattice M]

private def good (x : J → L) (i : J) : Prop :=
  (∀ j, i ≤ j → x j ≤ x i) ∧ (∀ j, j ≤ i → x i ≤ x j)

private def pivot (k : J) (x : J → L) (i : J) : L :=
  let a := if k ≤ i then x i ⊓ x k else x i
  if i ≤ k then a ⊔ x k else a

private lemma pivot_fix (k : J) (x : J → L) (i : J)
    (h₁ : k ≤ i → x i ≤ x k) (h₂ : i ≤ k → x k ≤ x i) :
    pivot k x i = x i := by
  have : (if k ≤ i then x i ⊓ x k else x i) = x i := by
    split <;> [exact inf_eq_left.mpr (h₁ ‹_›); rfl]
  simp only [pivot, this]
  split <;> [exact sup_eq_left.mpr (h₂ ‹_›); rfl]

private lemma pivot_good (k : J) (x : J → L) : good (pivot k x) k := by
  have hx := pivot_fix k x k (fun _ => le_rfl) (fun _ => le_rfl)
  constructor
  · intro j h
    rw [hx]
    simp only [pivot, ite_eq_left h]
    split
    · exact sup_le inf_le_right le_rfl
    · exact inf_le_right
  · intro j h
    rw [hx]
    simp only [pivot, ite_eq_left h]
    exact le_sup_right

private lemma pivot_le (k : J) (x : J → L) {i j} (h : i ≤ j) (hx : x j ≤ x i) :
    pivot k x j ≤ pivot k x i := by
  have : (if k ≤ j then x j ⊓ x k else x j) ≤
      (if k ≤ i then x i ⊓ x k else x i) := by
    split
    · split
      · exact inf_le_inf hx le_rfl
      · exact inf_le_left.trans hx
    · rename_i hk
      rw [ite_eq_right (fun hki => hk (hki.trans h))]
      exact hx
  simp only [pivot]
  split
  · rename_i hk
    rw [ite_eq_left (h.trans hk)]
    exact sup_le_sup this le_rfl
  · refine this.trans ?_
    by_cases hik : i ≤ k
    · rw [ite_eq_left hik]; exact le_sup_left
    · rw [ite_eq_right hik]

private lemma map_pivot {F : Type*} [FunLike F L M] [LatticeHomClass F L M] (p : F)
    (k : J) (x : J → L) (i : J) :
    p (pivot k x i) = pivot k (fun j => p (x j)) i := by
  simp only [pivot, apply_ite p, map_sup p, map_inf p]

public lemma exists_antitone_lift [Countable J]
    {F : Type*} [FunLike F L M] [LatticeHomClass F L M] (p : F)
    (hp : Function.Surjective p) {f : J → M} (hf : Antitone f) :
    ∃ x : J → L, Antitone x ∧ ∀ i, p (x i) = f i := by
  cases isEmpty_or_nonempty J
  · exact ⟨isEmptyElim, fun {i} => isEmptyElim i, fun i => isEmptyElim i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat J
  choose x hx using fun i => hp (f i)
  let y : ℕ → J → L := Nat.rec x (fun n => pivot (e n))
  have step (n) : y (n+1) = pivot (e n) (y n) := rfl
  have lift (n) : (fun i => p (y n i)) = f := by
    induction n with
    | zero => exact funext hx
    | succ n ih =>
      ext i
      rw [step, map_pivot, ih]
      exact pivot_fix _ _ _ (fun h => hf h) (fun h => hf h)
  have fix (n m) (hm : n+1 ≤ m) :
      good (y m) (e n) ∧ y m (e n) = y (n+1) (e n) := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨pivot_good _ _, rfl⟩
    | succ m hm ih =>
      rw [step]
      exact ⟨⟨fun i h => pivot_le _ _ h (ih.1.1 i h), fun i h => pivot_le _ _ h (ih.1.2 i h)⟩,
        (pivot_fix _ _ _ (ih.1.2 _) (ih.1.1 _)).trans ih.2⟩

  choose n hn using he
  have stable (i) (m) (hm : n i + 1 ≤ m) :
      good (y m) i ∧ y m i = y (n i+1) i := by
    simpa only [hn] using fix (n i) m hm
  refine ⟨fun i => y (n i+1) i, ?_, fun i => congrFun (lift (n i+1)) i⟩
  intro i j h
  let m := max (n i+1) (n j+1)
  have hi := stable i m (le_max_left ..)
  have hj := stable j m (le_max_right ..)
  exact hj.2.ge.trans ((hi.1.1 j h).trans hi.2.le)

end

namespace RankLimit

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [CompleteLattice M] [Ranked M]

public lemma lift_bounded (R : RankLimit U L c M) (hr : Function.Surjective R)
    {F : Score M} {a b : ℝ} (hab : a ≤ b) (hF : F.InRange a b) :
    ∃ f, R.HasScore f F ∧ ∀ i, (f i).InRange a b := by
  have ha : Antitone (fun q : ℚ => F.ge q) :=
    fun _ _ h => F.ge_antitone (Rat.cast_le.mpr h)
  obtain ⟨x, mx, hx⟩ := exists_antitone_lift R hr ha

  -- Enforce fixed endpoints.
  let k := Score.constant (L := ∀ i, L i)
  let y (q : ℚ) := (x q ⊓ (k b).ge q) ⊔ (k a).ge q
  have my : Antitone y := by
    intro p q h
    exact sup_le_sup (inf_le_inf (mx h) ((k b).ge_antitone (Rat.cast_le.mpr h)))
      ((k a).ge_antitone (Rat.cast_le.mpr h))
  have hy (q) : R (y q) = F.ge q := by
    have hk (c) : R ((k c).ge q) = (Score.constant c).ge q := by
      simp only [k, Score.ge_constant]
      split
      · exact map_top R
      · exact map_bot R
    unfold y
    rw [map_sup R, map_inf R, hk, hk, hx, inf_eq_left.mpr (hF.2 q), sup_eq_left.mpr (hF.1 q)]

  let g (i) (t : ℝ) := ⨅ q : ℚ, ⨅ (_ : (q : ℝ) < t), y q i
  have ga (i t) (ht : t ≤ a) : ⊤ ≤ g i t := by
    refine le_iInf₂ fun q hq => ?_
    have : y q = ⊤ := by
      simp [y, k, hq.le.trans ht]
    rw [this]
    exact le_rfl
  have gb (i t) (ht : b < t) : g i t ≤ ⊥ := by
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ht
    refine iInf₂_le_of_le q hq' ?_
    have : y q = ⊥ := by simp [y, k, hq.not_ge, (hab.trans_lt hq).not_ge]
    rw [this]
    exact le_rfl

  let f (i) : Score (L i) := {
    ge := g i
    ge_eq := fun t => by
      apply le_antisymm
      · exact le_iInf₂ fun s hs => le_iInf₂ fun q hq => iInf₂_le q (hq.trans hs)
      · refine le_iInf₂ fun q hq => ?_
        obtain ⟨s,hqs,hst⟩ := exists_between hq
        exact iInf₂_le_of_le s hst (iInf₂_le q hqs)
    iSup_ge_eq_top := top_unique (le_iSup_of_le a (ga i a le_rfl))
    iInf_ge_eq_bot := by
      obtain ⟨t,ht⟩ := exists_gt b
      exact bot_unique (iInf_le_of_le t (gb i t ht))
  }

  refine ⟨f, ⟨?_,?_⟩, fun i => ⟨fun t => ?_, fun t => ?_⟩⟩
  · intro t
    refine iSup₂_le fun s hs => ?_
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hs
    refine (F.ge_antitone hq'.le).trans ?_
    rw [← hy q]
    exact R.mono (.of_forall fun i =>
      le_iInf₂ fun _ hp => my (Rat.cast_le.mp (hp.trans hq).le) i)
  · intro t
    rw [F.ge_eq t]
    refine le_iInf₂ fun s hs => ?_
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hs
    refine le_trans ?_ (F.ge_antitone hq.le)
    rw [← hy q]
    exact R.mono (.of_forall fun _ => iInf₂_le q hq')
  · rw [Score.ge_constant]
    split
    · exact ga i t ‹_›
    · exact bot_le
  · rw [Score.ge_constant]
    split
    · exact le_top
    · exact gb i t (lt_of_not_ge ‹_›)

end RankLimit
end OAI.NumberTheory.Langlands
