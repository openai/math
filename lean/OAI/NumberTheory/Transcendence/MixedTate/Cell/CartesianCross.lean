module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohHomotopy
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# External products via projections

For presheaf complexes P,Q,S on a cartesian monoidal category, every
internal pairing `p : PairingF P Q S` induces an external product
`p.cross` by pulling the two inputs along the projections and then
pairing. This correspondence is moreover a bijection (inverse
`Cross.diagonal`).
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite
open MonoidalCategory CartesianMonoidalCategory BraidedCategory

namespace OAI.NumberTheory.Transcendence.Cx

universe u v w u' v' w'
variable {C : Type*} [Category* C]
  {P : Cᵒᵖ ⥤ Cx.{u}} {Q : Cᵒᵖ ⥤ Cx.{v}} {S : Cᵒᵖ ⥤ Cx.{w}}
  {P' : Cᵒᵖ ⥤ Cx.{u'}} {Q' : Cᵒᵖ ⥤ Cx.{v'}} {S' : Cᵒᵖ ⥤ Cx.{w'}}
  {i j k : ℤ}

variable (P) in
lemma map_op_f_twice {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (z : (P.obj (op Z)).E i) :
    (P.map f.op).f i ((P.map g.op).f i z) = (P.map (f ≫ g).op).f i z := by
  rw [op_comp, P.map_comp]; rfl

variable [CartesianMonoidalCategory C]


namespace PairingF

variable (p : PairingF P Q S)

/-- External product induced by an internal one. -/
def cross : Cross (tensor C) P Q S where
  app X Y := (p.app _).pre (P.map (fst X Y).op) (Q.map (snd X Y).op)
  naturality f g := by
    intro i j k h x y
    rw [Pairing.pre_f_apply, Pairing.pre_f_apply, p.naturality]
    simp only [map_op_f_twice]
    simp

lemma cross_app (X Y : C) :
    p.cross.app X Y = (p.app _).pre (P.map (fst X Y).op) (Q.map (snd X Y).op) := rfl

lemma cross_lift {X Y Z : C} (f : Z ⟶ X) (g : Z ⟶ Y) :
    (p.cross.app X Y).Maps (p.app (op Z))
      (P.map f.op) (Q.map g.op) (S.map (lift f g).op) := by
  intro i j k h x y
  erw [cross_app, Pairing.pre_f_apply, p.naturality, map_op_f_twice, map_op_f_twice,
    lift_fst, lift_snd]

lemma cross_pre (a : NatX P' P) (b : NatX Q' Q) :
    (p.pre a b).cross = p.cross.pre a b := by
  ext
  simp only [Cross.pre_app, cross_app, pre_app, Pairing.pre_f_apply, NatX.naturality_apply]

lemma cross_post (c : NatX S S') : (p.post c).cross = p.cross.post c := rfl

variable {p}

lemma Maps.cross {p' : PairingF P' Q' S'} {a : NatX P P'} {b : NatX Q Q'} {c : NatX S S'}
    (hp : p.Maps p' a b c) : p.cross.Maps p'.cross a b c := by
  intro X Y i j k h x y
  simp only [cross_app, Pairing.pre_f_apply, NatX.naturality_apply]
  exact hp _ h _ _

lemma Bilinear.cross {R : Type*} [Ring R] [ScalarF R P] [ScalarF R Q] [ScalarF R S]
    (hp : p.Bilinear R) : p.cross.Bilinear R :=
  fun _ _ => (hp _).pre (ScalarF.linear _) (ScalarF.linear _)

variable (p)

lemma cross_assoc (q : PairingF S P' Q') (r : PairingF Q P' S') (s : PairingF P S' Q')
    (ha : ∀ x, (p.app x).Assoc (q.app x) (r.app x) (s.app x)) :
    p.cross.Assoc q.cross r.cross s.cross Cell.monoidalAssoc := by
  intro X Y Z i j k ij jk n h g e x y z
  simp only [cross_app, Pairing.post_f_apply, Pairing.pre_f_apply, Cell.monoidalAssoc,
    Cell.monoidal_tensor_obj]
  rw [p.naturality, s.naturality, map_op_f_twice S', r.naturality]
  simp only [map_op_f_twice, Category.assoc, associator_hom_fst,
    associator_hom_snd_fst, associator_hom_snd_snd]
  exact ha _ h g e _ _ _

lemma cross_flip [BraidedCategory C] : p.flip.cross = p.cross.braid Cell.monoidalBraid := by
  ext X Y i j k h x y
  simp only [cross_app, flip_app, Cross.braid_app, Pairing.post_f_apply,
    Pairing.flip_f_apply, Pairing.pre_f_apply, Cell.monoidalBraid,
    Cell.monoidal_tensor_obj, map_zsmul]
  rw [p.naturality, map_op_f_twice, map_op_f_twice, braiding_hom_fst, braiding_hom_snd]

section

variable (m : PairingF P P P)

lemma cross_isAssoc (h : ∀ x, (m.app x).Assoc (m.app x) (m.app x) (m.app x)) :
    m.cross.IsAssoc := cross_assoc _ _ _ _ h

lemma cross_comm [BraidedCategory C] (h : m = m.flip) : m.cross.Comm :=
  (congrArg cross h).trans (cross_flip m)

lemma cross_isUnit (u : (P.obj (op (𝟙_ C))).E 0)
    (hu : (P.obj _).Cycle u)
    (l : ∀ (X : C) (i : ℤ) x, (m.app (op X)).f (zero_add i) ((P.map (toUnit X).op).f 0 u) x = x)
    (r : ∀ (X : C) (i : ℤ) x, (m.app (op X)).f (add_zero i) x ((P.map (toUnit X).op).f 0 u) = x) :
    m.cross.IsUnit u where
  cycle := hu
  left X i x := by
    rw [cross_app, Pairing.pre_f_apply, leftUnitor_hom,
      show fst (𝟙_ C) X = toUnit _ from Subsingleton.elim ..]
    exact l ..
  right X i x := by
    rw [cross_app, Pairing.pre_f_apply, rightUnitor_hom,
      show snd X (𝟙_ C) = toUnit _ from Subsingleton.elim ..]
    exact r ..

lemma cross_isUnit_of_dga (u : ∀ x, (P.obj x).E 0)
    (h : ∀ x, (m.app x).DGA (u x))
    (hu : ∀ X : C, (P.map (toUnit X).op).f 0 (u _) = u _) :
    m.cross.IsUnit (u _) := by
  apply cross_isUnit m _ (h _).cycle_one
  · intros; rw [hu, (h _).one_mul]
  · intros; rw [hu, (h _).mul_one]

end

namespace Homotopy

variable {p} {q : PairingF P Q S}

def cross (H : Homotopy p q) : Cross.Homotopy p.cross q.cross where
  app X Y := (H.app _).pre (P.map (fst X Y).op) (Q.map (snd X Y).op)
  naturality f g := by
    intro i j k h x y
    rw [Pairing.Homotopy.pre_s, Pairing.Homotopy.pre_s]
    erw [H.naturality]
    simp only [map_op_f_twice]
    simp

lemma cross_app (H : Homotopy p q) (X Y : C) :
    H.cross.app X Y = (H.app _).pre (P.map (fst X Y).op) (Q.map (snd X Y).op) := rfl

lemma Bilinear.cross {R : Type*} [Ring R] [ScalarF R P] [ScalarF R Q] [ScalarF R S]
    {H : Homotopy p q} (h : H.Bilinear R) : H.cross.Bilinear R := by
  intro X Y
  constructor <;> intro i j k e r x y <;>
    simp only [cross_app, Pairing.Homotopy.pre_s]
  · rw [ScalarF.linear, (h _).left]
  · rw [ScalarF.linear, (h _).right]

end Homotopy

lemma cross_commUpTo [BraidedCategory C] (m : PairingF P P P)
    (H : m.Homotopy m.flip) : m.cross.CommUpTo := by
  rw [Cross.CommUpTo, ← cross_flip]
  exact ⟨H.cross⟩

end PairingF

namespace Cross

variable (t : Cross (tensor C) P Q S)

/-- Internal product by restriction to the diagonal. -/
def diagonal : PairingF P Q S where
  app X := (t.app X.unop X.unop).post (S.map (lift (𝟙 X.unop) (𝟙 X.unop)).op)
  naturality {X Y} f := by
    intro i j k h x y
    obtain ⟨X⟩ := X; obtain ⟨Y⟩ := Y
    obtain ⟨f, rfl⟩ : ∃ g : Y ⟶ X, g.op = f := ⟨f.unop,rfl⟩
    rw [Pairing.post_f_apply, Pairing.post_f_apply, ← t.naturality, map_op_f_twice]
    erw [map_op_f_twice]
    simp

lemma diagonal_app (X : Cᵒᵖ) :
    t.diagonal.app X =
      (t.app X.unop X.unop).post (S.map (lift (𝟙 X.unop) (𝟙 X.unop)).op) := rfl

@[simp] lemma diagonal_cross : t.diagonal.cross = t := by
  ext X Y i j k h x y
  rw [PairingF.cross_app, Pairing.pre_f_apply, diagonal_app, Pairing.post_f_apply,
    ← t.naturality]
  erw [map_op_f_twice]
  simp

end Cross

namespace PairingF

@[simp] lemma cross_diagonal (p : PairingF P Q S) : p.cross.diagonal = p := by
  ext X i j k h x y
  rw [Cross.diagonal_app, Pairing.post_f_apply, p.cross_lift]
  simp

lemma cross_bijective :
    Function.Bijective (cross : PairingF P Q S → Cross (tensor C) P Q S) :=
  ⟨Function.LeftInverse.injective cross_diagonal, Function.RightInverse.surjective
    Cross.diagonal_cross⟩

/-! ## Whiskering and compatibility with maps along functors -/

variable {D : Type*} [Category* D] [CartesianMonoidalCategory D] (F : D ⥤ C)

lemma whisker_cross_app (p : PairingF P Q S) (X Y : D) :
    (p.whisker F.op).cross.app X Y =
      (p.cross.app _ _).post (S.map (lift (F.map (fst X Y)) (F.map (snd X Y))).op) :=
  ((Pairing.maps_iff ..).mp (p.cross_lift _ _)).symm

variable {P' : Dᵒᵖ ⥤ Cx} {Q' : Dᵒᵖ ⥤ Cx} {S' : Dᵒᵖ ⥤ Cx}
  {p : PairingF P Q S} {q : PairingF P' Q' S'}

/-- Use as the hypothesis to `Cross.cell_along`. -/
lemma Maps.cross_along {a : NatX P' (F.op ⋙ P)} {b : NatX Q' (F.op ⋙ Q)}
    {c : NatX S' (F.op ⋙ S)} (h : q.Maps (p.whisker F.op) a b c)
    (X Y : D) (t : F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y))
    (ht : t ≫ lift (F.map (fst X Y)) (F.map (snd X Y)) = 𝟙 _) :
    (q.cross.app X Y).Maps (p.cross.app _ _)
      (a.app _) (b.app _) ((S.map t.op).comp (c.app _)) := by
  intro i j k e x y
  rw [Hom.comp_f, AddMonoidHom.comp_apply, h.cross _ _]
  rw [whisker_cross_app, Pairing.post_f_apply]
  erw [map_op_f_twice, ht, op_id, S.map_id]
  rfl

end PairingF
end OAI.NumberTheory.Transcendence.Cx
