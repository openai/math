module

public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesOrientation
public import OAI.NumberTheory.Langlands.AG.StrongIso

/-! # Compatibility of orientation with concatenation -/

public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {u v w : List (Step n E)}

namespace chain

@[reassoc]
lemma right_vertex (i : ℕ) :
    right p k u v ≫ vertex p k v i = vertex p k _ (u.length + i) := rfl

@[reassoc]
lemma left_vertex {i : ℕ} (hi : i ≤ u.length) :
    left p k u v ≫ vertex p k u i = vertex p k _ i := by
  change vertex _ _ _ (min i u.length) = _
  rw [min_eq_left hi]

lemma right_nil : right p k [] v = 𝟙 (chain p k v) := by
  apply hom_ext_of_le
  intro i _
  rw [right_vertex, List.length_nil, Nat.zero_add]
  rfl

variable (p k) (s : Step n E)

lemma right_right_cons :
    right p k [s] (u ++ v) ≫ right p k u v = right p k (s::u) v := by
  apply hom_ext_of_le
  intro i _
  rw [Category.assoc, right_vertex, right_vertex]
  change vertex p k _ (1 + _) = vertex p k _ (u.length + 1 + i)
  rw [← Nat.add_assoc, Nat.add_comm 1]

lemma left_left_cons :
    left p k (s::u) v ≫ left p k [s] u = left p k [s] (u ++ v) := by
  apply hom_ext_of_le
  intro i hi
  have hi' : i ≤ (s::u).length := hi.trans (by simp)
  erw [Category.assoc, left_vertex (v := u) hi, left_vertex hi']
  exact (left_vertex hi).symm

lemma center_cons :
    right p k [s] (u ++ v) ≫ left p k u v =
      left p k (s::u) v ≫ right p k [s] u := by
  apply hom_ext_of_le
  intro i hi
  have hi' : [s].length + i ≤ (s::u).length := by simp; omega
  erw [Category.assoc, left_vertex hi, right_vertex, Category.assoc,
    right_vertex (v := u), left_vertex hi']
  rfl

lemma isPullback_core_cons :
    IsPullback (right p k [s] (u ++ v)) (left p k (s::u) v)
      (left p k u v) (right p k [s] u) := by
  refine .of_right ?_ (center_cons p k s) (isPullback p k u v).flip
  rw [right_right_cons]
  exact (isPullback p k (s::u) v).flip

variable [BM (Space k)] [Biv (Space k)] [ChainOrientation p k n E]
  [ChainOrientationLaws p k n E]

lemma src_proper (u : List (Step n E)) : BProper (src p k u) := by
  induction u with
  | nil => exact .iso _
  | cons s u ih =>
    exact (ih.base (isPullback p k [s] u).flip).comp (ChainOrientationLaws.proper _)

lemma orient_strong (u : List (Step n E)) :
    (orient p k u).Strong (- wordDim u : ℤ) := by
  induction u with
  | nil =>
    rw [orient_nil, wordDim_nil, Nat.cast_zero, neg_zero]
    exact BEquiv.strong_iso _
  | cons s u ih =>
    rw [orient_cons, wordDim_cons, Nat.cast_add, neg_add]
    exact (ChainOrientationLaws.strong _).thenAs (ih.base _) _

omit [ChainOrientationLaws p k n E] in
private lemma drop_nil (X : Space k) (l : X ⟶ X) (hl : l = 𝟙 X)
    (f : X ⟶ latSpace p k n E) (α : Op f) (hf : BRep f)
    {r : X ⟶ chain p k []} {t : X ⟶ latSpace p k n E}
    (h : IsPullback r l (src p k ([] : List (Step n E))) t) (e : l ≫ f = f) :
    α.thenAs ((orient p k []).base h) e = α := by
  subst l
  rw [orient_nil, (BEquiv.iso _).op_base h]
  exact α.thenAs_unit hf

lemma orient_singleton :
    orient p k [s] = ChainOrientation.step s := by
  rw [orient_cons]
  refine drop_nil p k (chain p k [s]) _ ?_ _ _ (ChainOrientationLaws.proper _).rep
    (isPullback p k [s] []).flip _
  exact hom_ext_of_le fun _ hi => left_vertex (v := []) hi

lemma orient_append (u v : List (Step n E)) :
    orient p k (u ++ v) =
      (orient p k u).thenAs ((orient p k v).base (isPullback p k u v).flip) left_src := by
  induction u with
  | nil =>
    have t : IsPullback (right p k [] v) (left p k [] v) (src p k v) (src p k []) := by
      rw [← tgt_nil]
      exact (isPullback p k [] v).flip
    have e : right p k [] v ≫ src p k v = src p k ([]++v) := by rw [right_nil]; rfl
    rw [Op.base_congr _ (t := t) rfl tgt_nil,
      (orient p k v).interchange _ (src_proper p k _).rep
        (src_proper p k _).rep t e _]
    exact (drop_nil p k (chain p k v) _ right_nil _ _ (src_proper p k _).rep t.flip e).symm
  | cons s u ih =>
    rw [show orient p k (s::u ++ v) = _ from orient_cons p k (u := u ++ v) s,
      orient_cons p k (u := u), ih,
      Op.thenAs_base _ _ (src_proper p k _).rep
        ((src_proper p k _).rep.base (isPullback p k u v).flip)
        (isPullback p k [s] u).flip (isPullback_core_cons p k s) (left_left_cons p k s),
      Op.base_base]

    erw [Op.base_congr _ (t := (isPullback p k (s::u) v).flip)
      (right_right_cons p k s (u := u) (v := v)) (right_tgt (u := [s]) (v := u))]
    symm
    exact Op.assoc _ _ _ (ChainOrientationLaws.proper s).rep
      ((src_proper p k _).rep.base (isPullback p k [s] u).flip)
      ((src_proper p k _).rep.base (isPullback p k (s::u) v).flip)
      _ _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.chain
