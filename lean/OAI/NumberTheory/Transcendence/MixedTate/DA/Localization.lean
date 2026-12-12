module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Defs
public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# API for the localization Q

`DAgm.lift`, `liftOp` (contravariant). Strict on objects.
`map_induction` to prove statements about morphisms (path induction);
`naturality`, `naturalityOp` reduce naturality to the image of cell morphisms.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.DAgm

variable {k : Type} [Field k] {A B : Cell (SmFT k)}

def qIso {f : A ⟶ B} (h : W k f) : (Q k).obj A ≅ (Q k).obj B where
  hom := (Q k).map f
  inv := ⟨Localization.Construction.wInv f h⟩
  hom_inv_id := Hom.inj (Localization.Construction.wIso f h).hom_inv_id
  inv_hom_id := Hom.inj (Localization.Construction.wIso f h).inv_hom_id

@[simp] lemma qIso_hom {f : A ⟶ B} (h : W k f) : (qIso h).hom = (Q k).map f := rfl

@[reassoc (attr := simp)] lemma qIso_hom_inv {f : A ⟶ B} (h : W k f) :
    (Q k).map f ≫ (qIso h).inv = 𝟙 _ := (qIso h).hom_inv_id

@[reassoc (attr := simp)] lemma qIso_inv_hom {f : A ⟶ B} (h : W k f) :
    (qIso h).inv ≫ (Q k).map f = 𝟙 _ := (qIso h).inv_hom_id

lemma isIso_Q_map {f : A ⟶ B} (h : W k f) : IsIso ((Q k).map f) :=
  (qIso h).isIso_hom

lemma Q_inverts (k : Type) [Field k] : (W k).IsInvertedBy (Q k) :=
  fun _ _ _ => isIso_Q_map

private def fromLoc : (W k).Localization ⥤ DAgm k where
  obj X := ⟨(Localization.Construction.objEquiv (W k)).symm X⟩
  map f := ⟨f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Path induction for morphisms in motives. -/
@[elab_as_elim] lemma map_induction
    {P : ∀ {X Y : DAgm k}, (X ⟶ Y) → Prop} {X Y : DAgm k} (f : X ⟶ Y)
    (map : ∀ {A B} (g : A ⟶ B), P ((Q k).map g))
    (inv : ∀ {A B} (g : A ⟶ B) (h : W k g), P (qIso h).inv)
    (comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), P f → P g → P (f ≫ g)) :
    P f := by
  let P' : MorphismProperty (W k).Localization := fun _ _ g => P (fromLoc.map g)
  have : P'.IsStableUnderComposition := ⟨fun f g => comp (fromLoc.map f) (fromLoc.map g)⟩
  change P' f.val
  rw [Localization.Construction.morphismProperty_eq_top P' (@map) (@inv)]
  trivial

variable {D : Type*} [Category* D]

section

variable (F : Cell (SmFT k) ⥤ D) (h : (W k).IsInvertedBy F)

@[implicit_reducible] def lift (h : (W k).IsInvertedBy F) : DAgm k ⥤ D where
  obj X := F.obj X.cell
  map f := (Localization.Construction.lift F h).map f.val
  map_id _ := (Localization.Construction.lift F h).map_id _
  map_comp f g := (Localization.Construction.lift F h).map_comp f.val g.val

@[simp] lemma lift_obj (X) : (lift F h).obj X = F.obj X.cell := rfl

@[simp] lemma lift_fac : Q k ⋙ lift F h = F :=
  Localization.Construction.fac F h

@[simp] lemma lift_map (f : A ⟶ B) : (lift F h).map ((Q k).map f) = F.map f := by
  have : (lift F h).map ((Q k).map f) = 𝟙 (F.obj A) ≫ F.map f ≫ 𝟙 _ :=
    Functor.congr_hom (lift_fac F h) f
  simpa using this

end

lemma uniq (G H : DAgm k ⥤ D) (w : Q k ⋙ G = Q k ⋙ H) : G = H := by
  have : fromLoc ⋙ G = fromLoc ⋙ H :=
    Localization.Construction.uniq _ _ w
  exact CategoryTheory.Functor.ext (F := G) (G := H)
    (fun X => Functor.congr_obj this ((W k).Q.obj X.cell))
    (fun _ _ f => Functor.congr_hom this f.val)

def strictLocalization :
    Localization.StrictUniversalPropertyFixedTarget (Q k) (W k) D :=
  ⟨Q_inverts _, lift, lift_fac, uniq⟩

instance : (Q k).IsLocalization (W k) :=
  Functor.IsLocalization.mk' _ _ strictLocalization strictLocalization

lemma naturality (G H : DAgm k ⥤ D) (a : ∀ X, G.obj X ⟶ H.obj X)
    (h : ∀ ⦃A B⦄ (g : A ⟶ B), G.map ((Q k).map g) ≫ a _ = a _ ≫ H.map ((Q k).map g))
    {X Y} (f : X ⟶ Y) :
    G.map f ≫ a Y = a X ≫ H.map f := by
  induction f using map_induction with
  | map g => exact h g
  | inv g w =>
    have := isIso_Q_map w
    rw [← cancel_mono (H.map ((Q k).map g)), Category.assoc, Category.assoc, ← h,
      ← Category.assoc, ← G.map_comp, ← H.map_comp, qIso_inv_hom]
    simp
  | comp f g ih ih' =>
    rw [G.map_comp, Category.assoc, ih', ← Category.assoc, ih, Category.assoc, ← H.map_comp]

open Opposite

section
variable (F : (Cell (SmFT k))ᵒᵖ ⥤ D)
  (h : ∀ ⦃A B⦄ (f : A ⟶ B), W k f → IsIso (F.map f.op))

include h in
lemma liftOp_aux : (W k).IsInvertedBy F.rightOp := by
  intro A B f w
  have := h f w
  change IsIso (F.map f.op).op
  infer_instance

@[implicit_reducible] def liftOp
    (h : ∀ ⦃A B⦄ (f : A ⟶ B), W k f → IsIso (F.map f.op)) : (DAgm k)ᵒᵖ ⥤ D where
  obj X := F.obj (op X.unop.cell)
  map f := ((lift F.rightOp (liftOp_aux F h)).map f.unop).unop
  map_id _ := congrArg Quiver.Hom.unop (CategoryTheory.Functor.map_id _ _)
  map_comp _ _ := congrArg Quiver.Hom.unop (CategoryTheory.Functor.map_comp _ _ _)

@[simp] lemma liftOp_obj (X) : (liftOp F h).obj (op X) = F.obj (op X.cell) := rfl

@[simp] lemma liftOp_map (f : A ⟶ B) :
    (liftOp F h).map ((Q k).map f).op = F.map f.op :=
  congrArg Quiver.Hom.unop (lift_map F.rightOp (liftOp_aux F h) f)

end

lemma naturalityOp (G H : (DAgm k)ᵒᵖ ⥤ D) (a : ∀ X, G.obj (op X) ⟶ H.obj (op X))
    (h : ∀ ⦃A B⦄ (g : A ⟶ B),
      G.map ((Q k).map g).op ≫ a _ = a _ ≫ H.map ((Q k).map g).op)
    {X Y} (f : X ⟶ Y) :
    G.map f.op ≫ a X = a Y ≫ H.map f.op :=
  congrArg Quiver.Hom.unop (naturality H.rightOp G.rightOp (fun X => (a X).op)
    (fun _ _ g => congrArg Quiver.Hom.op (h g).symm) f).symm

open Cell AlgebraicGeometry

lemma W_nsmul_id (A : Cell (SmFT k)) (n : ℕ) (hn : n ≠ 0) : W k (n • 𝟙 A) :=
  Thick.of (.rat A n hn)

lemma W_line (X : SmFT k) : W k (singleMap (SmFT.fst X (SmFT.line k))) :=
  Thick.of (.line X)

instance (X : SmFT k) :
    IsIso ((Q k).map (singleMap (SmFT.fst X (SmFT.line k)))) :=
  isIso_Q_map (W_line X)

variable {X Y U V : SmFT k} {p : Y ⟶ X} {a : V ⟶ U} {b : V ⟶ Y} {i : U ⟶ X}

lemma W_nis (e : IsNisExcision i.base.hom p.base.hom)
    (h : IsPullback a.base.hom b.base.hom i.base.hom p.base.hom) :
    W k (pairMap b i a p (SmFT.pb_comm h)) :=
  Thick.of (.nis e h)

lemma isIso_nis (e : IsNisExcision i.base.hom p.base.hom)
    (h : IsPullback a.base.hom b.base.hom i.base.hom p.base.hom) :
    IsIso ((Q k).map (pairMap b i a p (SmFT.pb_comm h))) :=
  isIso_Q_map (W_nis e h)

lemma W_gal {I : Type} [Fintype I] [Nonempty I] {σ : I → (Y ⟶ Y)}
    (h : SmFT.Gal p σ) : W k (galMap p σ h.over) :=
  Thick.of (.gal h)

end OAI.NumberTheory.Transcendence.DAgm
