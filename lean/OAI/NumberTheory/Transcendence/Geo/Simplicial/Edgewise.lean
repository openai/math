module

public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Rowwise
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal

/-!
# Edgewise subdivision

For subdivision using two copies of the ordinal, we show both projections
are homology equivalences. This uses the bisimplicial decalage. Also
interpolate the two restrictions by a simplicial homotopy.
-/

noncomputable section
open CategoryTheory Simplicial Opposite

universe u

namespace OAI.NumberTheory.Transcendence.SC
open Cx

/-- Homology invariance under a simplicial homotopy (explicit family
formulation). -/
public lemma family_eq_H (A : Type*) [AddCommGroup A] {X Y : SSet.{u}}
    (f g : X ⟶ Y) (P : ∀ d, (d ⟶ ⦋1⦌) → X.obj (op d) → Y.obj (op d))
    (hp : ∀ {d d'} (θ : d ⟶ ⦋1⦌) (α : d' ⟶ d) x,
      Y.map α.op (P d θ x) = P d' (α ≫ θ) (X.map α.op x))
    (h0 : ∀ d x, P d (SimplexCategory.const _ _ 0) x = f.app _ x)
    (h1 : ∀ d x, P d (SimplexCategory.const _ _ 1) x = g.app _ x)
    (i : ℤ) :
    (chainMap A f).H i = (chainMap A g).H i := by
  let p : Product (yoneda.obj ⦋1⦌) X Y := {
    app := fun {d} => P d.unop
    natural := fun α θ x => hp θ α.unop x }
  have e := (p.prism A (𝟙 _)).symm.H_eq i
  refine ((congrArg (fun l => (chainMap A l).H i) ?_).trans e).trans
    (congrArg (fun l => (chainMap A l).H i) ?_)
  · ext d x; exact (h0 _ _).symm
  · ext d x; exact h1 _ _

namespace Edgewise
open AugmentedSimplexCategory
variable {a b c a' b' : SimplexCategory}

@[expose] public section

abbrev cat := tensorObjOf
abbrev inL := inl'
abbrev inR := inr'

abbrev vertex (a : SimplexCategory) := Fin (a.len+1)

lemma separate (i : vertex a) (j : vertex b) :
    (inL a b).toOrderHom i < (inR a b).toOrderHom j := by
  rw [inL, inR, inl'_eval, inr'_eval, Fin.lt_def]
  simp
  omega

abbrev catMap := @tensorHomOf

lemma inL_catMap (f : a ⟶ a') (g : b ⟶ b') :
    inL a b ≫ catMap f g = f ≫ inL a' b' :=
  inl_comp_tensorHom (x₁ := .of a) (y₁ := .of a') (x₂ := .of b) (y₂ := .of b') f g

lemma inR_catMap (f : a ⟶ a') (g : b ⟶ b') :
    inR a b ≫ catMap f g = g ≫ inR a' b' :=
  inr_comp_tensorHom (x₁ := .of a) (y₁ := .of a') (x₂ := .of b) (y₂ := .of b') f g

lemma cat_ext {f g : cat a b ⟶ c} (hl : inL a b ≫ f = inL a b ≫ g)
    (hr : inR a b ≫ f = inR a b ≫ g) : f = g :=
  tensorObj_hom_ext (x := .of a) (y := .of b) (z := .of c) f g hl hr

def concat (f : a ⟶ c) (g : b ⟶ c)
    (h : ∀ i j, f.toOrderHom i ≤ g.toOrderHom j) : cat a b ⟶ c := by
  let u (i : Fin ((a.len+1)+(b.len+1))) :=
    Fin.addCases (motive := fun _ => vertex c) f.toOrderHom g.toOrderHom i
  have hu : Monotone u := by
    intro i j hij
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [u] at *
    · exact f.toOrderHom.monotone hij
    · exact h _ _
    · simp [Fin.le_def] at hij; omega
    · exact g.toOrderHom.monotone hij
  exact SimplexCategory.mkHom {
    toFun i := u (i.cast (Nat.succ_add a.len _).symm)
    monotone' := fun _ _ h => hu h }

lemma inL_concat (f : a ⟶ c) (g : b ⟶ c) (h) :
    inL a b ≫ concat f g h = f := by
  ext i
  change ((concat f g h).toOrderHom ((inL a b).toOrderHom i)).val = _
  rw [inl'_eval a b i]
  change (Fin.addCases (motive := fun _ => vertex c) f.toOrderHom g.toOrderHom
    (((i.castAdd (b.len+1)).cast _).cast _)).val = _
  rw [Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left]

lemma inR_concat (f : a ⟶ c) (g : b ⟶ c) (h) :
    inR a b ≫ concat f g h = g := by
  ext i
  change ((concat f g h).toOrderHom ((inR a b).toOrderHom i)).val = _
  rw [inR, inr'_eval]
  change (Fin.addCases (motive := fun _ => vertex c) f.toOrderHom g.toOrderHom
    (((i.natAdd (a.len+1)).cast _).cast _)).val = _
  rw [Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right]

section
variable (f g : a ⟶ b) (h : ∀ i, f.toOrderHom i ≤ g.toOrderHom i)

def interp (f g : a ⟶ b) (h : ∀ i, f.toOrderHom i ≤ g.toOrderHom i)
    (θ : a ⟶ ⦋1⦌) : a ⟶ b :=
  SimplexCategory.mkHom {
    toFun i := if θ.toOrderHom i = 0 then f.toOrderHom i else g.toOrderHom i
    monotone' := by
      intro i j hij
      dsimp only
      split
      · split
        · exact f.toOrderHom.monotone hij
        · exact (f.toOrderHom.monotone hij).trans (h j)
      · split
        · rename_i hi hj; exact (hi (((θ.toOrderHom.monotone hij).trans_eq hj).antisymm (Fin.zero_le _))).elim
        · exact g.toOrderHom.monotone hij }

lemma interp_apply (θ : a ⟶ ⦋1⦌) (i) :
    (interp f g h θ).toOrderHom i =
      if θ.toOrderHom i = 0 then f.toOrderHom i else g.toOrderHom i := rfl
lemma interp_zero : interp f g h (SimplexCategory.const _ _ 0) = f := ConcreteCategory.hom_ext _ _ fun _ => rfl
lemma interp_one : interp f g h (SimplexCategory.const _ _ 1) = g := ConcreteCategory.hom_ext _ _ fun _ => rfl

lemma interp_nat (θ : a ⟶ ⦋1⦌)
    (α : a' ⟶ a) (β : b' ⟶ b) (f' g' : a' ⟶ b') (h')
    (hf : α ≫ f = f' ≫ β) (hg : α ≫ g = g' ≫ β) :
    α ≫ interp f g h θ = interp f' g' h' (α ≫ θ) ≫ β := by
  refine ConcreteCategory.hom_ext _ _ fun i => ?_
  change (interp f g h θ).toOrderHom _ = β.toOrderHom ((interp f' g' h' _).toOrderHom i)
  rw [interp_apply, interp_apply, show (α ≫ θ).toOrderHom i = θ.toOrderHom (α.toOrderHom i) from rfl]
  split
  · exact ConcreteCategory.congr_hom hf i
  · exact ConcreteCategory.congr_hom hg i

end

/-- Sliding between the two copies. -/
def slide (θ : a ⟶ ⦋1⦌) : a ⟶ cat a a :=
  interp _ _ (fun i => (separate i i).le) θ

lemma inL_le_slide (θ : a ⟶ ⦋1⦌) (i) :
    (inL a a).toOrderHom i ≤ (slide θ).toOrderHom i := by
  rw [slide, interp_apply]
  split; exact le_rfl; exact (separate _ _).le

lemma slide_nat (θ : a ⟶ ⦋1⦌) (α : a' ⟶ a) :
    α ≫ slide θ = slide (α ≫ θ) ≫ catMap α α :=
  interp_nat _ _ _ _ _ _ _ _ _ (inL_catMap _ _).symm (inR_catMap _ _).symm

lemma slide_zero : slide (SimplexCategory.const a _ 0) = inL _ _ := interp_zero ..
lemma slide_one : slide (SimplexCategory.const a _ 1) = inR _ _ := interp_one ..

def splice : Bi SimplexCategoryᵒᵖ where
  obj z := op (cat z.1.unop z.2.unop)
  map f := (catMap f.1.unop f.2.unop).op
  map_id _ := Quiver.Hom.unop_inj (cat_ext (by simp [inL_catMap]) (by simp [inR_catMap]))
  map_comp _ _ := Quiver.Hom.unop_inj (cat_ext
    (by simp [← Category.assoc, inL_catMap]; rw [Category.assoc, Category.assoc, inL_catMap])
    (by simp [← Category.assoc, inR_catMap]; rw [Category.assoc, Category.assoc, inR_catMap]))

variable (X : SSet.{u})

@[implicit_reducible] def dec : Bi (Type u) := splice ⋙ X

/-- (Two-fold) edgewise subdivision. -/
@[implicit_reducible] def sd : SSet.{u} := (dec X).diag

def left : dec X ⟶ Bi.left X where
  app _ := X.map (inL _ _).op
  naturality _ _ f :=
    ((X.map_comp _ _).symm.trans (congrArg (fun g => X.map (Quiver.Hom.op g))
      (inL_catMap f.1.unop f.2.unop))).trans (X.map_comp _ _)

def early : sd X ⟶ X := Bi.diagTo (left X)

def late : sd X ⟶ X where
  app _ := X.map (inR _ _).op
  naturality _ _ f :=
    ((X.map_comp _ _).symm.trans (congrArg (fun g => X.map (Quiver.Hom.op g))
      (inR_catMap f.unop f.unop))).trans (X.map_comp _ _)

end

variable (X : SSet.{u}) (A : Type*) [AddCommGroup A]

lemma pullback_square (f : a ⟶ b) (f' : a' ⟶ b')
    (α : a' ⟶ a) (β : b' ⟶ b)
    (h : α ≫ f = f' ≫ β) (x : X.obj (op b)) :
    X.map α.op (X.map f.op x) = X.map f'.op (X.map β.op x) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, h]

public lemma early_late (i : ℤ) :
    (chainMap A (early X)).H i = (chainMap A (late X)).H i :=
  family_eq_H A _ _ (fun _ θ x => X.map (slide θ).op x)
    (fun θ α x => pullback_square X _ _ _ _ (slide_nat θ α) x)
    (fun _ _ => by rw [slide_zero]; rfl)
    (fun _ _ => by rw [slide_one]; rfl) i

def last (a b : SimplexCategory) := SimplexCategory.const b a (Fin.last _)

def retract (a b : SimplexCategory) : cat a b ⟶ a :=
  concat (𝟙 _) (last a b) (fun _ _ => Fin.le_last _)

lemma inL_retract : inL a b ≫ retract a b = 𝟙 a := by
  unfold retract
  exact inL_concat _ _ _

lemma inR_retract : inR a b ≫ retract a b = last a b := by
  unfold retract
  exact inR_concat _ _ _

lemma retract_nat (β : b' ⟶ b) : catMap (𝟙 _) β ≫ retract a b = retract a b' := by
  apply cat_ext
  · rw [← Category.assoc, inL_catMap, Category.id_comp, inL_retract, inL_retract]
  · rw [← Category.assoc, inR_catMap, Category.assoc, inR_retract, inR_retract]
    ext; rfl

def tail (a) (θ : b ⟶ ⦋1⦌) :=
  interp (last a b ≫ inL a b) (inR a b) (fun _ => (separate _ _).le) θ

def drag (a) (θ : b ⟶ ⦋1⦌) : cat a b ⟶ cat a b :=
  concat (inL a b) (tail a θ) (by
    intro i j
    erw [tail, interp_apply]
    split
    · exact (inL a b).toOrderHom.monotone (Fin.le_last _)
    · exact (separate _ _).le)

lemma inL_drag (θ : b ⟶ ⦋1⦌) : inL a b ≫ drag a θ = inL a b := by
  unfold drag
  exact inL_concat _ _ _

lemma inR_drag (θ : b ⟶ ⦋1⦌) : inR a b ≫ drag a θ = tail a θ := by
  unfold drag
  exact inR_concat _ _ _

lemma drag_nat (β : b' ⟶ b) (θ : b ⟶ ⦋1⦌) :
    catMap (𝟙 _) β ≫ drag a θ = drag a (β ≫ θ) ≫ catMap (𝟙 _) β := by
  apply cat_ext
  · rw [← Category.assoc, inL_catMap, Category.id_comp, ← Category.assoc,
      inL_drag, inL_drag, inL_catMap, Category.id_comp]
  · rw [← Category.assoc, ← Category.assoc, inR_catMap, Category.assoc, inR_drag, inR_drag]
    apply interp_nat
    · rw [Category.assoc, inL_catMap, Category.id_comp]; ext; rfl
    · rw [inR_catMap]

lemma drag_zero : drag a (SimplexCategory.const b _ 0) = retract a b ≫ inL _ _ := by
  rw [drag, retract]
  exact cat_ext
    (by erw [← Category.assoc, inL_concat, inL_concat, Category.id_comp])
    (by erw [← Category.assoc, inR_concat, inR_concat, tail, interp_zero])

lemma drag_one : drag a (SimplexCategory.const b _ 1) = 𝟙 _ := by
  rw [drag]
  exact cat_ext (by erw [inL_concat, Category.comp_id])
    (by erw [inR_concat, tail, interp_one, Category.comp_id])

variable (p : ℕ)

def rowSection : (Bi.left X).row p ⟶ (dec X).row p where
  app _ := X.map (retract _ _).op
  naturality _ _ f := ConcreteCategory.hom_ext _ _ (fun x =>
    (pullback_square X _ _ _ (𝟙 _) ((retract_nat f.unop).trans (Category.comp_id _).symm) x).symm)

lemma section_left : rowSection X p ≫ Bi.rowMap (left X) p = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  change X.map (retract _ _).op ≫ X.map (inL _ _).op = 𝟙 _
  erw [← X.map_comp, ← op_comp, retract, inL_concat, op_id, X.map_id]

lemma row_qiso : (chainMap A (Bi.rowMap (left X) p)).Qiso := by
  apply qiso_of_inverse _ (chainMap A (rowSection X p))
  · intro i
    rw [← chainMap_comp, ← Hom.id_H, ← chainMap_id]
    exact family_eq_H A _ _ (fun _ θ x => X.map (drag ⦋p⦌ θ).op x)
      (fun θ α x => pullback_square X _ _ _ _ (drag_nat α θ) x)
      (fun _ _ => by rw [drag_zero, op_comp, X.map_comp]; rfl)
      (fun _ _ => by rw [drag_one, op_id, X.map_id]; rfl) i
  · intro i
    rw [← chainMap_comp, section_left, chainMap_id, Hom.id_H]

public theorem early_qiso : (chainMap A (early X)).Qiso :=
  Bi.diag_chain_qiso A (left X) (row_qiso X A)

public theorem late_qiso : (chainMap A (late X)).Qiso := by
  intro i
  rw [← early_late]
  exact early_qiso X A i

end Edgewise
end OAI.NumberTheory.Transcendence.SC
