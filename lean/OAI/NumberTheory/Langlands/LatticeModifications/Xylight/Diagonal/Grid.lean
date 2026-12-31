module

public import OAI.NumberTheory.Langlands.Cube.Triangle
public import OAI.NumberTheory.Langlands.DG.Exact
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Word cubes for generation

A word in nonnegative steps gives a cube at each base, in a poset viewed
as a category. `Killed`: all the totals of its images vanish. If a word
is killed so is the word with another letter inserted. Conversely
killing an extension of a word means inverting a transition between
totals for that word.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Xylight.Diagonal

open DG _root_.CategoryTheory Limits Cube

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {X : Type} [PartialOrder X] [AddCommGroup X] [IsOrderedAddMonoid X]
  {C : Type} [Category C] [Preadditive C] [Linear ℚ C]
  (F : X ⥤ C) {T : DGCat.{0}} [Stable T] (P : Enh (cpx C) T)
  {n : ℕ}

def total : (Vtx n ⥤ X) ⥤ T.Obj :=
  (Functor.whiskeringRight _ _ _).obj F ⋙ totFunctor n C ⋙ P.h

omit [AddCommGroup X] [IsOrderedAddMonoid X] in
lemma link_iff (i : Fin (n+1)) (Y : Vtx (n+1) ⥤ X) :
    IsIso ((total F P).map (Functor.whiskerRight (link i) Y)) ↔
      IsZero ((total F P).obj Y) := by
  obtain ⟨g,t⟩ := Cube.tri i (Y ⋙ F)
  exact TriCat.tri.iso₁_iff (P.exact t)

abbrev Step (X : Type) [Zero X] [LE X] := {x : X // 0 ≤ x}

/-- Word cube, based at x. -/
def walk (v : Fin n → Step X) (x : X) : Vtx n ⥤ X where
  obj s := x + ∑ j, if s j then (v j).1 else 0
  map {s t} f := homOfLE (add_le_add le_rfl (Finset.sum_le_sum fun j _ => by
    have := (f j).le
    revert this
    cases s j <;> cases t j <;> simp [(v j).2]))

lemma walk_face (i : Fin (n+1)) (v : Fin (n+1) → Step X) (x : X) (b : Bool) :
    faceF i b ⋙ walk v x = walk (fun j => v (i.succAbove j))
      (if b then x + (v i).1 else x) := by
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ => Subsingleton.elim ..)
  intro s
  simp only [Functor.comp_obj, walk, faceF]
  rw [Fin.sum_univ_succAbove _ i]
  cases b <;> simp [face_i, face_succ, add_assoc]

def Killed (l : List (Step X)) : Prop :=
  ∀ ⦃m⦄ (v : Fin m → Step X), List.ofFn v = l →
    ∀ x, IsZero ((total F P).obj (walk v x))

omit [Stable T] in
lemma killed_ofFn (v : Fin n → Step X)
    (h : ∀ x, IsZero ((total F P).obj (walk v x))) :
    Killed F P (List.ofFn v) := by
  intro m w e
  have : m = n := by simpa using congrArg List.length e
  subst m
  rwa [List.ofFn_injective e]

variable {F P}

lemma killed_insert (i : Fin (n+1)) (v : Fin (n+1) → Step X)
    (h : Killed F P (List.ofFn fun j => v (i.succAbove j))) :
    Killed F P (List.ofFn v) := by
  refine killed_ofFn _ _ _ fun x => (link_iff F P i _).mp ?_
  refine IsZero.isIso ?_ ?_ _
  all_goals rw [walk_face]; exact h _ rfl _

lemma Killed.concat {l} (h : Killed F P l) (a) : Killed F P (l ++ [a]) := by
  obtain ⟨m,v,rfl⟩ : ∃ (m : ℕ) (v : Fin m → Step X), List.ofFn v = l :=
    ⟨_,l.get,by simp⟩
  let w : Fin (m+1) → Step X := Fin.snoc v a
  have : List.ofFn v ++ [a] = List.ofFn w := by
    rw [List.ofFn_succ']
    simp [w]
  rw [this]
  apply killed_insert (Fin.last m)
  simpa [w]

lemma Killed.append {l} (h : Killed F P l) (k) : Killed F P (l ++ k) := by
  induction k generalizing l with
  | nil => simpa
  | cons a k ih => simpa using ih (h.concat a)

lemma Killed.second {a l} (h : Killed F P (a :: l)) (b) :
    Killed F P (a :: b :: l) := by
  obtain ⟨m,v,rfl⟩ : ∃ (m : ℕ) (v : Fin m → Step X), List.ofFn v = l :=
    ⟨_,l.get,by simp⟩
  let w : Fin (m+2) → Step X := Fin.cons a (Fin.cons b v)
  have : a :: b :: List.ofFn v = List.ofFn w := by simp [List.ofFn_succ, w]
  rw [this]
  apply killed_insert (Fin.succ 0)
  rw [List.ofFn_succ]
  simpa [w]

lemma Killed.seconds {a l} (h : Killed F P (a :: l)) (k) :
    Killed F P (a :: (k ++ l)) := by
  induction k with
  | nil => exact h
  | cons b k ih => exact ih.second _

variable (F P)

def IsoStep (Y Z : Vtx n ⥤ X) : Prop :=
  ∃ t : Y ⟶ Z, IsIso ((total F P).map t)

variable {F P}

omit [AddCommGroup X] [IsOrderedAddMonoid X] [Stable T] in
lemma IsoStep.trans {Y Z W : Vtx n ⥤ X}
    (h : IsoStep F P Y Z) (k : IsoStep F P Z W) : IsoStep F P Y W := by
  rcases h with ⟨t,_⟩
  rcases k with ⟨u,_⟩
  exact ⟨t ≫ u, by rw [Functor.map_comp]; infer_instance⟩

lemma Killed.isoStep {a l} (h : Killed F P (a :: l))
    {v : Fin n → Step X} (e : List.ofFn v = l) (x : X) :
    IsoStep F P (walk v x) (walk v (x + a.1)) := by
  let w : Fin (n+1) → Step X := Fin.cons a v
  have i : IsoStep F P (faceF 0 false ⋙ walk w x) (faceF 0 true ⋙ walk w x) :=
    ⟨_, (link_iff F P 0 _).mpr (h _ (by simp [w, List.ofFn_succ, e]) x)⟩
  simpa [walk_face,w] using i

lemma Killed.isoSteps {a l} (h : Killed F P (a :: l))
    {v : Fin n → Step X} (e : List.ofFn v = l) (x : X) (m : ℕ) :
    IsoStep F P (walk v x) (walk v (x + m • a.1)) := by
  induction m with
  | zero =>
    rw [zero_smul, add_zero]
    exact ⟨𝟙 _, by infer_instance⟩
  | succ m ih =>
    rw [succ_nsmul, ← add_assoc]
    exact ih.trans (h.isoStep e _)

private def emptyIso (X : Vtx 0 ⥤ C) :
    cpx.single C (X.obj ⊥) ≅ tot X :=
  cpx.permIso _ _
    (show Unit ≃ Vtx 0 from ⟨fun _ => ⊥, fun _ => (), fun _ => rfl,
      fun _ => Subsingleton.elim _ _⟩)
    (by rintro ⟨⟩; change 0 = (codim _ : ℤ); simp [codim])
    (fun _ => Iso.refl _)
    (by
      rintro ⟨⟩ ⟨⟩
      change 𝟙 _ ≫ delta X ⊥ ⊥ = 0 ≫ 𝟙 _
      simp [delta, Cube.inc, Cube.sign])

variable (F P)

def Dark (x : X) : Prop := IsZero (P.ob (cpx.single C (F.obj x)))

omit [AddCommGroup X] [IsOrderedAddMonoid X] [Stable T] in
lemma nil_iff (Y : Vtx 0 ⥤ X) :
    Dark F P (Y.obj ⊥) ↔ IsZero ((total F P).obj Y) :=
  (P.h.mapIso (emptyIso (Y ⋙ F))).isZero_iff

variable {F P}

omit [Stable T] in
lemma Killed.dark (h : Killed F P []) (x : X) : Dark F P x := by
  have := (nil_iff F P _).mpr (h Fin.elim0 (by simp) x)
  simpa [walk] using this

omit [AddCommGroup X] [IsOrderedAddMonoid X] in
lemma isZero_of_dark (Y : Vtx n ⥤ X) (h : ∀ s, Dark F P (Y.obj s)) :
    IsZero ((total F P).obj Y) := by
  induction n with
  | zero => exact (nil_iff F P _).mp (h _)
  | succ n ih =>
    exact (link_iff F P 0 _).mp (IsZero.isIso (ih _ (fun _ => h _))
      (ih _ (fun _ => h _)) _)

omit [AddCommGroup X] [IsOrderedAddMonoid X] in
lemma IsoStep.through {Y Z : Vtx n ⥤ X}
    (h : IsoStep F P Y Z) (W : Vtx n ⥤ X)
    (dark : ∀ s, Dark F P (W.obj s))
    (low : ∀ s, Y.obj s ≤ W.obj s) (high : ∀ s, W.obj s ≤ Z.obj s) :
    IsZero ((total F P).obj Y) := by
  let p : Y ⟶ W := { app := fun s => homOfLE (low s) }
  let q : W ⟶ Z := { app := fun s => homOfLE (high s) }
  obtain ⟨t,it⟩ := h
  rw [IsZero.iff_id_eq_zero, ← cancel_mono ((total F P).map t)]
  rw [zero_comp,Category.id_comp,show t = p ≫ q from Subsingleton.elim ..,Functor.map_comp,
    (isZero_of_dark W dark).eq_of_tgt ((total F P).map p) 0, zero_comp]

end OAI.NumberTheory.Langlands.LatticeModifications.Xylight.Diagonal
