module

public import OAI.NumberTheory.Langlands.AG.Charted.PerfectPresentation
import OAI.NumberTheory.Langlands.AG.Binary
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Gluing sections over two reduced closed subsets -/

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Amplify

open AG Space QC Filter
open Set

variable {k : Type} [Field k] {X : Space k}

namespace Pair

-- Same argument as Binary.extend_zero now with data on both pieces;
-- pair space etc from ../../AG/Binary (private there).
variable {Y Z : Space k}

private def pair (Y Z : Space k) : Space k where
  obj A := Y A ⊕ Z A
  map φ := Sum.map (Y.map φ) (Z.map φ)
  map_id x := by cases x <;> simp
  map_comp _ _ x := by cases x <;> simp

private def fst : Y ⟶ pair Y Z where
  app := Sum.inl
  naturality _ _ := rfl

private def snd : Z ⟶ pair Y Z where
  app := Sum.inr
  naturality _ _ := rfl

private def fold (i : Y ⟶ X) (j : Z ⟶ X) : pair Y Z ⟶ X where
  app := Sum.elim i.app j.app
  naturality φ x := by
    cases x with
    | inl y => exact i.naturality φ y
    | inr z => exact j.naturality φ z

private theorem reduced (hy : Reduced Y) (hz : Reduced Z) : Reduced (pair Y Z) := by
  intro _ y
  cases y with
  | inl y => exact map_mem_red fst (mapsTo_univ _ _) (hy y)
  | inr z => exact map_mem_red snd (mapsTo_univ _ _) (hz z)

variable {i : Y ⟶ X} {j : Z ⟶ X} {M : QC X}

variable (s : ((pull i).obj M).Sec) (u : ((pull j).obj M).Sec)

def extend : ((pull (fold i j)).obj M).Sec where
  eval
    | .inl y => s.eval y
    | .inr z => u.eval z
  naturality := by
    rintro _ _ y _ φ rfl
    cases y with
    | inl y => exact s.naturality φ (x := y) rfl
    | inr z => exact u.naturality φ (x := z) rfl

lemma glue [ProperDescent k] (hx : PerfectPresentation X)
    (hi : ClosedImm i) (hy : Reduced Y)
    (hj : ClosedImm j) (hz : Reduced Z)
    (cover : ∀ x, x ∈ range (ptMap i) ∨ x ∈ range (ptMap j))
    (hm : M.IsBundle)
    (overlap : ∀ A : CommAlgCat.{0} k, IsField A → ∀ (y : Y A) (z : Z A) (e : i.app y = j.app z),
      M.move e (s.eval y) = u.eval z) :
    ∃ t : M.Sec, t.pull i = s ∧ t.pull j = u := by
  have hu : UniversallyClosed (fold i j) := by
    refine .pair fst snd hi.universallyClosed hj.universallyClosed ?_
    rintro ⟨A, y|z, p⟩
    · exact .inl ⟨point y p, rfl⟩
    · exact .inr ⟨point z p, rfl⟩
  have ho : Function.Surjective (ptMap (fold i j)) := by
    intro x
    rcases cover x with (⟨y, rfl⟩|⟨z, rfl⟩)
    · exact ⟨ptMap fst y, (ptMap_comp ..).symm⟩
    · exact ⟨ptMap snd z, (ptMap_comp ..).symm⟩
  have := hi.mono
  have := hj.mono
  obtain ⟨t, et⟩ := ProperDescent.sec hx hu ho (reduced hy hz) hm (extend s u) (by
    rintro A hA (a|a) (b|b) e
    · obtain rfl := app_injective i (show i.app a = i.app b from e)
      rfl
    · exact overlap A hA a b e
    · change j.app a = i.app b at e
      change M.move e (u.eval a) = s.eval b
      erw [← overlap A hA b a e.symm, move_move, move_rfl]
    · obtain rfl := app_injective j (show j.app a = j.app b from e)
      rfl)
  exact ⟨t, congrArg (Sec.pull fst) et, congrArg (Sec.pull snd) et⟩

end Pair

@[expose] public section

variable {S T : Set X.Pt} {L : Line X}

def inc (h : S ⊆ T) : (X.red S).space ⟶ (X.red T).space :=
  Subsp.restrict _ _ (𝟙 X) (map_mem_red _ (by intro x hx; rw [ptMap_id]; exact h hx))

abbrev On (L : Line X) (S : Set X.Pt) := ((pull (X.red S).ι).obj L.sheaf).Sec

def res (h : S ⊆ T) (s : On L T) : On L S := s.pull (inc h)

variable [ChartedAPI k] (hc : Charted X)
include hc

lemma closed_inc (h : S ⊆ T) (hS : IsClosed S) (hT : IsClosed T) : ClosedImm (inc h) :=
  ClosedImm.of_comp (g := (X.red T).ι) (hc.red_closed hS) (hc.red_closed hT).affine.separated

private lemma mem_inc (h : S ⊆ T) (hT : IsClosed T) (x : (X.red T).space.Pt)
    (hx : ptMap (X.red T).ι x ∈ S) : x ∈ Set.range (ptMap (inc h)) := by
  rw [← range_red S] at hx
  obtain ⟨y, e⟩ := hx
  exact ⟨y, (hc.red_closed hT).pt.injective (by rw [← ptMap_comp]; exact e)⟩

lemma paste [ProperDescent k] (hS : IsClosed S) (hT : IsClosed T) (s : On L S) (t : On L T)
    (agree : ∀ (A : CommAlgCat.{0} k), IsField A → ∀ (x : (X.red (S ∩ T)).space A),
      (res inter_subset_left s).eval x = (res inter_subset_right t).eval x) :
    ∃ u : On L (S ∪ T), res subset_union_left u = s ∧ res subset_union_right u = t := by
  have h := hS.union hT
  refine Pair.glue (i := inc (subset_union_left (s := S) (t := T)))
    (j := inc subset_union_right) (M := (pull (X.red (S ∪ T)).ι).obj L.sheaf) s t
    (hc.red h.isLocallyClosed).perfectPresentation
    (closed_inc hc subset_union_left hS h) (reduced_red _)
    (closed_inc hc subset_union_right hT h) (reduced_red _) ?_
    (L.isLine.isBundle.pull _) ?_
  · intro x
    have hx : ptMap (X.red (S ∪ T)).ι x ∈ S ∪ T :=
      (range_red _).subset (mem_range_self _)
    exact hx.imp (mem_inc hc _ h x) (mem_inc hc _ h x)
  · rintro A hA ⟨x, hx⟩ ⟨y, hy⟩ e
    obtain rfl : x = y := congrArg Subtype.val e
    have := hA.isDomain
    exact agree A hA ⟨x, (mem_red_iff x).mpr fun p =>
      ⟨(mem_red_iff x).mp hx p, (mem_red_iff x).mp hy p⟩⟩

end
end OAI.NumberTheory.Langlands.LatticeModifications.Amplify
