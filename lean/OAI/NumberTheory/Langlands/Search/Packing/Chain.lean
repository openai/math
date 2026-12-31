module

public import OAI.NumberTheory.Langlands.Grid.Cogrid
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-! A finite chain of cuts fits in a score, hence its indicators admit a
joint grid with an arbitrary extra score. -/

namespace OAI.NumberTheory.Langlands.Search.Packing

variable {L ι : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

public lemma chain_score [Finite ι] (x : ι → L)
    (h : ∀ i j, x i ≤ x j ∨ x j ≤ x i) :
    ∃ f : Score L, ∀ i, ∃ t, f.ge t = x i := by
  classical
  let := Fintype.ofFinite ι
  let t i := rk (⊤ : L) - rk (x i) + 1
  have p (i) : 0 < t i :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr (rk_mono le_top)) zero_lt_one
  let e i := (Score.ind (x i)).scale (t i)
  have eq (i j) : (e i).ge (t j) = if t j ≤ t i then x i else ⊥ := by
    rw [Score.ge_scale _ (p i), Score.ge_ind, ite_eq_right (div_pos (p j) (p i)).not_ge]
    simp only [div_le_one (p i)]
  have b (i j) : (e i).ge (t j) ≤ x j := by
    rw [eq]
    split
    next ht =>
      by_contra hn
      have e := rk_strictMono (lt_of_le_not_ge ((h i j).resolve_left hn) hn)
      unfold t at ht
      linarith
    exact bot_le
  have aux (s : Finset ι) : ∃ f : Score L, (∀ i, f.ge (t i) ≤ x i) ∧
      ∀ i ∈ s, x i ≤ f.ge (t i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.constant 0, fun i => by simp [(p i).not_ge], by simp⟩
    | insert i s _ ih =>
      obtain ⟨f, hf, hs⟩ := ih
      refine ⟨e i ⊔ f, fun j => sup_le (b i j) (hf j), fun j hj => ?_⟩
      rw [Score.ge_sup]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [eq, ite_eq_left le_rfl]
        exact le_sup_left
      exact le_sup_of_le_right (hs j hj)
  obtain ⟨f, hf, hg⟩ := aux Finset.univ
  exact ⟨f, fun i => ⟨_, le_antisymm (hf i) (hg i (Finset.mem_univ i))⟩⟩

public lemma chain_cogrid [Finite ι] (x : ι → L)
    (h : ∀ i j, x i ≤ x j ∨ x j ≤ x i) (F : Score L) :
    Grid.Cogrid (fun i : Option ι => i.elim F (fun j => Score.ind (x j))) := by
  obtain ⟨f,r⟩ := chain_score x h
  have a (i : Option ι) : ∃ g, (F.pairGrid f).Realizes (i.elim F (fun j => Score.ind (x j))) g := by
    cases i with
    | none => exact ⟨_, F.realizes_fst f⟩
    | some i =>
      obtain ⟨t,ht⟩ := r i
      have q := F.realizes_snd f
      have g := (F.pairGrid f).realizes_ind (q.event_ge t)
      rw [q.cut_ge, ht] at g
      exact ⟨_,g⟩
  choose _ r using a
  exact Grid.Cogrid.of_realizes r

end OAI.NumberTheory.Langlands.Search.Packing
