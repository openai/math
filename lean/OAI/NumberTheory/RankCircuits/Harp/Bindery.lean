/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Book

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq EC Igneous

open Square

private lemma best_plus {D : Type*} (R : D → ℝ → Prop)
    (ok : ∃ t, 0 ≤ t ∧ ∃ d, R d t) :
    ∃ d t, R d t ∧ ∀ e u, 0 ≤ u → R e u → t ≤ u+1 := by
  let s := {t | 0 ≤ t ∧ ∃ d, R d t}
  have lo : BddBelow s := ⟨0,fun _ h => h.1⟩
  obtain ⟨t,ht,h⟩ := exists_lt_of_csInf_lt (show s.Nonempty from ok)
    (show sInf s < sInf s + 1 by linarith)
  obtain ⟨d,r⟩ := ht.2
  exact ⟨d,t,r,fun e u p r' => h.le.trans
    (add_le_add (csInf_le lo ⟨p,e,r'⟩) le_rfl)⟩

private lemma family_best {I D : Type*} (R : I → D → ℝ → Prop)
    (ok : ∀ i, ∃ t, 0 ≤ t ∧ ∃ d, R i d t) :
    ∃ c : I → D, ∀ i, ∃ t, R i (c i) t ∧ ∀ e u, 0 ≤ u → R i e u → t ≤ u+1 :=
  ⟨fun i => (best_plus (R i) (ok i)).choose,
    fun i => (best_plus (R i) (ok i)).choose_spec⟩

variable {E : Env} {I J : Obj.{0}}

/-- Simultaneous cheap writing. -/
theorem written_family (a : Book E I) (b : Book E J)
    [f : HFinite J] (w : ∀ i, Written b (a i)) :
    ∃ c : I ⟶ᵢ (J ⟶ᵢ (field E).K),
      (∀ i j, heightS.Mod (NF.weil (c i j))) ∧ ∀ i, blend b (c i) = a i := by
  have ok (i) : ∃ t : ℝˢ, 0 ≤ t ∧ ∃ d, blend b d = a i ∧ ∀ j, NF.weil (d j) ≤ t := by
    obtain ⟨d,g,e⟩ := w i
    obtain ⟨t,-,bound⟩ := weil_bound f d g
    exact ⟨max t 0,le_max_right .., _, e,fun j => (bound j).trans (le_max_left ..)⟩
  obtain ⟨c,h⟩ :
      ∃ c : I ⟶ᵢ (J ⟶ᵢ (field E).K), ∀ i, ∃ t,
        (blend b (c i) = a i ∧ ∀ j, NF.weil (c i j) ≤ t) ∧
        ∀ d u, 0 ≤ u → (blend b d = a i ∧ ∀ j, NF.weil (d j) ≤ u) → t ≤ u+1 := by
    standardize with ok
    exact family_best _ ok
  refine ⟨c,fun i j => ?_,fun i => (h i).choose_spec.1.1⟩
  obtain ⟨d,g,e⟩ := w i
  obtain ⟨u,m,bound⟩ := weil_bound f d g
  obtain ⟨t,⟨-,l⟩,k⟩ := h i
  have le := k d (max u 0) (le_max_right ..)
    ⟨e,fun j => (bound j).trans (le_max_left ..)⟩
  trop only [l j,le,m]

end OAI.NumberTheory.RankCircuits.Harp
