module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chain
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.StepIndex

/-! # Concatenation and other operations on chains -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}
variable {u v w : List (Step n E)} {X : Space k}

namespace chain

lemma tgt_nil : tgt p k ([] : List (Step n E)) = src p k [] :=
  Space.hom_ext fun _ x => x.tgt_nil

variable (p k n E) in
@[simps app]
def nil : latSpace p k n E ⟶ chain p k ([] : List (Step n E)) where
  app x := Path.nil _ x
  naturality _ _ := rfl

@[reassoc (attr := simp)] lemma nil_src :
    nil p k n E ≫ src p k [] = 𝟙 _ := rfl

@[reassoc (attr := simp)] lemma src_nil :
    src p k [] ≫ nil p k n E = 𝟙 _ :=
  Space.hom_ext fun _ x => x.eq_nil.symm

instance : IsIso (src p k ([] : List (Step n E))) := ⟨_, src_nil, nil_src⟩

variable (p k u v) in
@[simps app]
def left : chain p k (u ++ v) ⟶ chain p k u where
  app x := x.left
  naturality _ _ := rfl

variable (p k u v) in
@[simps app]
def right : chain p k (u ++ v) ⟶ chain p k v where
  app x := x.right
  naturality _ _ := rfl

@[reassoc (attr := simp)] lemma left_src : left p k u v ≫ src p k u = src p k _ := rfl

@[reassoc (attr := simp)] lemma right_tgt : right p k u v ≫ tgt p k v = tgt p k _ := rfl

@[reassoc (attr := simp)] lemma left_tgt :
    left p k u v ≫ tgt p k u = vertex p k _ u.length := rfl

@[reassoc (attr := simp)] lemma right_src :
    right p k u v ≫ src p k v = vertex p k _ u.length := rfl

@[reassoc] lemma condition :
    left p k u v ≫ tgt p k u = right p k u v ≫ src p k v := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma append_ext {f g : X ⟶ chain p k (u ++ v)}
    (l : f ≫ left p k u v = g ≫ left p k u v)
    (r : f ≫ right p k u v = g ≫ right p k u v) :
    f = g := by
  refine Space.hom_ext fun _ x => ?_
  have ll : (f.app x).left = (g.app x).left := congrArg (·.app x) l
  have rr : (f.app x).right = (g.app x).right := congrArg (·.app x) r
  have e := (f.app x).append_left_right
  simp only [ll, rr, Path.append_left_right] at e
  exact e.symm

section
variable (f : X ⟶ chain p k u) (g : X ⟶ chain p k v)
    (h : f ≫ tgt p k u = g ≫ src p k v)

/-- Concatenate chains over arbitrary space. -/
@[simps app]
def append : X ⟶ chain p k (u ++ v) where
  app x := (f.app x).append (g.app x) (congrArg (·.app x) h)
  naturality φ x := by
    simp only [f.naturality, g.naturality]
    refine (Path.map_append _ _ _ _ ?_).symm
    exact fun _ _ _ => latSpace.mapEdge φ

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc (attr := simp)] lemma append_left : append f g h ≫ left p k u v = f :=
  Space.hom_ext fun _ _ => by simp

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc (attr := simp)] lemma append_right : append f g h ≫ right p k u v = g :=
  Space.hom_ext fun _ _ => by simp

@[reassoc (attr := simp)] lemma append_src :
    append f g h ≫ src p k _ = f ≫ src p k _ := rfl

@[reassoc (attr := simp)] lemma append_tgt :
    append f g h ≫ tgt p k _ = g ≫ tgt p k _ := rfl

lemma comp_append {Y : Space k} (k : Y ⟶ X) :
    k ≫ append f g h = append (k ≫ f) (k ≫ g) (by simp only [Category.assoc, h]) := rfl

end

variable (p k u v) in
lemma isPullback : IsPullback (left p k u v) (right p k u v) (tgt p k u) (src p k v) :=
  .mk' condition (fun _ _ _ => append_ext)
    (fun _ f g h => ⟨append f g h, append_left .., append_right ..⟩)

variable (p k) in
/-- Transport across word equality. -/
@[simps app]
def cast (h : u = v) : chain p k u ⟶ chain p k v where
  app x := x.cast h
  naturality _ _ := rfl

@[simp] lemma cast_refl : cast p k (rfl : u = u) = 𝟙 _ := rfl

@[reassoc (attr := simp)] lemma cast_src (h : u = v) :
    cast p k h ≫ src p k _ = src p k _ := rfl

@[reassoc (attr := simp)] lemma cast_tgt (h : u = v) :
    cast p k h ≫ tgt p k _ = tgt p k _ := rfl

@[reassoc (attr := simp)] lemma cast_vertex (h : u = v) (i : ℕ) :
    cast p k h ≫ vertex p k _ i = vertex p k _ i := rfl

@[reassoc (attr := simp)] lemma cast_cast (h : u = v) (h' : v = w) :
    cast p k h ≫ cast p k h' = cast p k (h.trans h') := rfl

instance (h : u = v) : IsIso (cast p k h) := by subst v; rw [cast_refl]; infer_instance

set_option backward.isDefEq.respectTransparency.types false in
lemma append_assoc (f : X ⟶ chain p k u) (g : X ⟶ chain p k v)
    (g' : X ⟶ chain p k w) (h : f ≫ tgt p k _ = g ≫ src p k _)
    (h' : g ≫ tgt p k _ = g' ≫ src p k _) :
    append (append f g h) g' h' ≫ cast p k (List.append_assoc ..) =
      append f (append g g' h') h := by
  ext
  simp [Path.append_assoc]

variable (p k w) in
/-- Reverse all steps. -/
@[simps app]
def rev : chain p k w ⟶ chain p k (Step.dual w) where
  app x := x.rev Step.rev (fun _ _ _ h => h.rev)
  naturality _ _ := rfl

@[reassoc (attr := simp)] lemma rev_src : rev p k w ≫ src p k _ = tgt p k _ := rfl

@[reassoc (attr := simp)] lemma rev_tgt : rev p k w ≫ tgt p k _ = src p k _ := rfl

@[reassoc] lemma rev_vertex (i : ℕ) :
    rev p k w ≫ vertex p k _ i = vertex p k _ (w.length - i) := rfl

@[reassoc (attr := simp)] lemma rev_rev :
    rev p k w ≫ rev p k _ = cast p k (Step.dual_dual _).symm := by
  apply hom_ext_of_le
  intro i hi
  simp only [Step.length_dual] at hi
  rw [Category.assoc, rev_vertex, rev_vertex, Step.length_dual, Nat.sub_sub_self hi, cast_vertex]

instance : IsIso (rev p k w) := by
  refine ⟨rev p k _ ≫ cast p k (Step.dual_dual _), by simp, ?_⟩
  apply hom_ext_of_le
  intro i hi
  rw [Category.assoc, rev_vertex, Category.assoc, cast_vertex, rev_vertex,
    Category.id_comp, ← Step.length_dual w, Nat.sub_sub_self hi]

set_option backward.isDefEq.respectTransparency.types false in
lemma rev_append (f : X ⟶ chain p k u) (g : X ⟶ chain p k v)
    (h : f ≫ tgt p k _ = g ≫ src p k _) :
    append f g h ≫ rev p k _ ≫ cast p k (Step.dual_append u v) =
      append (g ≫ rev p k v) (f ≫ rev p k u) h.symm := by
  refine Space.hom_ext fun _ x => ext fun i => ?_
  simp only [comp_app, cast_app, append_app, rev_app, Path.cast_v, Path.rev_v,
    List.length_append]
  by_cases hi : i < v.length
  · rw [show u.length + v.length - i = u.length + (v.length - i) by omega,
      Path.append_v_right, Path.append_v_left _ _ _ (by simpa using Nat.le_of_lt hi), Path.rev_v]
  rw [Path.append_v_left _ _ _ (by omega), Path.append_v, Step.length_dual,
    ite_eq_right hi, Path.rev_v]
  congr 1
  omega

end chain
end OAI.NumberTheory.Langlands.LatticeModifications
