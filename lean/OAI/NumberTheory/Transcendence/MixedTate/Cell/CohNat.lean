module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Map

/-!
# Naturality of cell cochains, and scalars

* `A.cohNat (α : NatX P Q)` the induced map `A.coh P ⟶ₖ A.coh Q`.
  `A.cohTrans` categorical spelling (same universe).
* `A.cohMapIso F Q : (A.map F).coh Q ≅ A.coh (F.op ⋙ Q)`.
* `A.cohAlong F (α : NatX P (F.op ⋙ Q))` the map
  `A.coh P ⟶ₖ (A.map F).coh Q`.
* Scalar action instance `[ScalarF R P] → (A.coh P).Scalar R`.
-/

@[expose] public section
noncomputable section
open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence
open Cx (NatX ScalarF)

attribute [local simp] Cell.functor_comp_obj

universe v u v' u' v'' u'' w z t
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]
variable {P : Cᵒᵖ ⥤ Cx.{w}} {Q : Cᵒᵖ ⥤ Cx.{z}} {n : ℤ}

lemma Cell.functor_op_obj_op (F : C ⥤ D) (X : C) :
    F.op.obj (op X) = op (F.obj X) := rfl

attribute [local simp] Cell.functor_op_obj_op

/-- Like `ScalarF.comp`, avoiding instance wrappers.
To use effectively:
```
attribute [local simp] Cell.functor_comp_obj
attribute [local instance] ScalarF.comp'
```
-/
@[implicit_reducible]
def Cx.ScalarF.comp' (R : Type*) [Ring R] (F : D ⥤ C) (P : C ⥤ Cx) [ScalarF R P] :
    ScalarF R (F ⋙ P) where
  scalar i := (inferInstance : (P.obj (F.obj i)).Scalar R)
  linear f := ScalarF.linear (F.map f)

attribute [local instance] ScalarF.comp'

-- The syntactic shape of (P.obj _) changes after simp.
local notation "app₀" => @DFunLike.coe (no_index _) _ _ _

namespace ZArrow
variable {X Y : C}

@[simp] lemma act_of' (P : Cᵒᵖ ⥤ Cx) (f : X ⟶ Y) :
    app₀ (act P) (FreeAbelianGroup.of f) = P.map f.op := act_of P f

@[simp] lemma act_comp' (P : Cᵒᵖ ⥤ Cx) {Z : C} (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    app₀ (act P) (comp f g) = act P g ≫ act P f := act_comp P f g

lemma act_nat_apply (α : NatX P Q) (f : X ⟶ℤ Y) (x : (P.obj (op Y)).E n) :
    (act Q f).f n ((α.app _).f n x) = (α.app _).f n ((act P f).f n x) := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*, α.naturality_apply]

lemma act_nat (α : NatX P Q) (f : X ⟶ℤ Y) :
    (act Q f).comp (α.app _) = (α.app _).comp (act P f) := by
  ext
  exact act_nat_apply ..

lemma act_mapZ (Q : Dᵒᵖ ⥤ Cx.{z}) (F : C ⥤ D) (f : X ⟶ℤ Y) :
    app₀ (act Q) (mapZ F f) = act (F.op ⋙ Q) f := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

lemma act_linear (P : Cᵒᵖ ⥤ Cx.{w}) (R : Type*) [Ring R] [ScalarF R P] (f : X ⟶ℤ Y) :
    (act P f).Linear R := by
  induction f using FreeAbelianGroup.induction_on
  · rw [map_zero]; exact Cx.Hom.linear_zero
  · rw [act_of]; exact Cx.linear_map P _
  · rw [map_neg]; exact Cx.Hom.Linear.neg ‹_›
  · rw [map_add]; exact Cx.Hom.Linear.add ‹_› ‹_›

end ZArrow

namespace Cell
open ZArrow
variable (A : Cell C) {B : Cell C}

/-- Applying a natural transformation to cell cochains. -/
def cohNat (α : NatX P Q) : A.coh P ⟶ₖ A.coh Q where
  f n :=
    { toFun x :=
        ⟨fun i q => (α.app _).f q (x.val i q),
          fun i q h => by simp [x.supp i q h]⟩
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  comm h x := by ext; simp [val_d, act_nat_apply]

@[simp] lemma val_cohNat (α : NatX P Q) (x : (A.coh P).E n) (i q) :
    ((A.cohNat α).f n x).val i q = (α.app _).f q (x.val i q) := rfl

@[simp] lemma cohNat_id (P : Cᵒᵖ ⥤ Cx) :
    A.cohNat (.id P) = Cx.Hom.id _ := rfl

@[simp] lemma cohNat_comp {R : Cᵒᵖ ⥤ Cx} (β : NatX Q R) (α : NatX P Q) :
    A.cohNat (β.comp α) = (A.cohNat β).comp (A.cohNat α) := rfl

@[simp] lemma cohNat_zero : A.cohNat (0 : NatX P Q) = 0 := rfl
@[simp] lemma cohNat_add (α β : NatX P Q) : A.cohNat (α + β) = A.cohNat α + A.cohNat β := rfl
@[simp] lemma cohNat_sub (α β : NatX P Q) : A.cohNat (α - β) = A.cohNat α - A.cohNat β := rfl
@[simp] lemma cohNat_neg (α : NatX P Q) : A.cohNat (-α) = -A.cohNat α := rfl
@[simp] lemma cohNat_nsmul (k : ℕ) (α : NatX P Q) :
    A.cohNat (k • α) = k • A.cohNat α := rfl
@[simp] lemma cohNat_zsmul (k : ℤ) (α : NatX P Q) :
    A.cohNat (k • α) = k • A.cohNat α := rfl

lemma cohNat_naturality {A : Cell C} (α : NatX P Q) (f : A ⟶ B) :
    (pull Q f).comp (B.cohNat α) = (A.cohNat α).comp (pull P f) := by
  ext; simp [val_pull, act_nat_apply]

lemma cohNat_congr {α β : NatX P Q} (h : ∀ i, α.app (op (A.X i)) = β.app (op (A.X i))) :
    A.cohNat α = A.cohNat β := by ext; simp [h]

section
variable {Q R : Cᵒᵖ ⥤ Cx.{w}}

/-- Categorical version of `cohNat`. -/
def cohTrans (τ : P ⟶ Q) : A.coh P ⟶ A.coh Q := A.cohNat (.ofNatTrans τ)

@[simp] lemma cohTrans_toNatTrans (α : NatX P Q) :
    A.cohTrans α.toNatTrans = A.cohNat α := rfl

@[simp] lemma cohNat_ofNatTrans (τ : P ⟶ Q) :
    A.cohNat (.ofNatTrans τ) = A.cohTrans τ := rfl

@[simp] lemma val_cohTrans (τ : P ⟶ Q) (x : (A.coh P).E n) (i q) :
    ((A.cohTrans τ).f n x).val i q = (τ.app _).f q (x.val i q) := rfl

@[simp] lemma cohTrans_id : A.cohTrans (𝟙 P) = 𝟙 _ := rfl
@[simp] lemma cohTrans_comp (τ : P ⟶ Q) (υ : Q ⟶ R) :
    A.cohTrans (τ ≫ υ) = A.cohTrans τ ≫ A.cohTrans υ := rfl

@[reassoc] lemma cohTrans_naturality {A : Cell C} (τ : P ⟶ Q) (f : A ⟶ B) :
    pull P f ≫ A.cohTrans τ = B.cohTrans τ ≫ pull Q f :=
  (cohNat_naturality (.ofNatTrans τ) f).symm

@[implicit_reducible] def cohTransFunctor : (Cᵒᵖ ⥤ Cx.{w}) ⥤ Cx where
  obj := A.coh
  map := A.cohTrans
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma cohTransFunctor_obj : A.cohTransFunctor.obj P = A.coh P := rfl
@[simp] lemma cohTransFunctor_map (τ : P ⟶ Q) :
    A.cohTransFunctor.map τ = A.cohTrans τ := rfl

instance (τ : P ⟶ Q) [IsIso τ] : IsIso (A.cohTrans τ) :=
  inferInstanceAs (IsIso (A.cohTransFunctor.map τ))

def cohNatIso (e : P ≅ Q) : A.coh P ≅ A.coh Q := A.cohTransFunctor.mapIso e

@[simp] lemma cohNatIso_hom (e : P ≅ Q) : (A.cohNatIso e).hom = A.cohTrans e.hom := rfl
@[simp] lemma cohNatIso_inv (e : P ≅ Q) : (A.cohNatIso e).inv = A.cohTrans e.inv := rfl

end

/-! ## Comparing cochains on mapped cells -/

variable (F : C ⥤ D)

section
variable (Q : Dᵒᵖ ⥤ Cx.{z})

/-- Cochains on a mapped cell; identity on all entries. -/
def cohMapIso : (A.map F).coh Q ≅ A.coh (F.op ⋙ Q) where
  hom :=
    { f _ := ⟨⟨fun x => ⟨x.val, x.supp⟩, rfl⟩, fun _ _ => rfl⟩
      comm := by
        intro a b h z
        ext i q
        change (((A.coh (F.op ⋙ Q)).d h) (⟨z.val, z.supp⟩ : (A.coh (F.op ⋙ Q)).E a)).val i q =
          ((((A.map F).coh Q).d h) z).val i q
        rw [val_d, val_d]
        simp [act_mapZ] }
  inv :=
    { f _ := ⟨⟨fun x => ⟨x.val, x.supp⟩, rfl⟩, fun _ _ => rfl⟩
      comm := by
        intro a b h z
        ext i q
        change ((((A.map F).coh Q).d h) (⟨z.val, z.supp⟩ : ((A.map F).coh Q).E a)).val i q =
          (((A.coh (F.op ⋙ Q)).d h) z).val i q
        rw [val_d, val_d]
        simp [act_mapZ] }
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp] lemma val_cohMapIso_hom (x : ((A.map F).coh Q).E n) (i q) :
    ((A.cohMapIso F Q).hom.f n x).val i q = x.val i q := rfl
@[simp] lemma val_cohMapIso_inv (x : (A.coh (F.op ⋙ Q)).E n) (i q) :
    ((A.cohMapIso F Q).inv.f n x).val i q = x.val i q := rfl

variable {A}

@[reassoc] lemma cohMapIso_naturality (f : A ⟶ B) :
    pull Q (mapMap F f) ≫ (A.cohMapIso F Q).hom =
      (B.cohMapIso F Q).hom ≫ pull (F.op ⋙ Q) f := by
  ext; simp [val_pull, act_mapZ]

lemma cohMapIso_nat {R : Dᵒᵖ ⥤ Cx} (α : NatX Q R) :
    (A.cohMapIso F R).hom.comp ((A.map F).cohNat α) =
      (A.cohNat (α.whisker F.op)).comp (A.cohMapIso F Q).hom := rfl

variable {F} {G : C ⥤ D}

@[simp] lemma val_pull_mapTrans (τ : F ⟶ G)
    (x : ((A.map G).coh Q).E n) (i q) :
    ((pull Q (A.mapTrans τ)).f n x).val i q =
      (Q.map (τ.app (A.X i)).op).f q (x.val i q) := by
  rw [(A.mapTrans_spot τ i).toRow.val_pull, act_of]

@[reassoc] lemma cohMapIso_trans (τ : F ⟶ G) :
    pull Q (A.mapTrans τ) ≫ (A.cohMapIso F Q).hom =
      (A.cohMapIso G Q).hom ≫ A.cohTrans (Functor.whiskerRight (NatTrans.op τ) Q) := by
  ext; simp

end

section
variable {A} (G : D ⥤ E) (R : Eᵒᵖ ⥤ Cx.{z})
attribute [local simp] Cell.functor_id_obj
variable (P)

@[simp] lemma val_pull_mapIdIso_hom
    (x : (A.coh P).E n) (i q) :
    ((pull P (A.mapIdIso).hom).f n x).val i q = x.val i q := by
  simp [val_pull]

@[simp] lemma val_pull_mapIdIso_inv
    (x : ((A.map (𝟭 C)).coh P).E n) (i q) :
    ((pull P (A.mapIdIso).inv).f n x).val i q = x.val i q := by
  simp [val_pull]

@[simp] lemma val_pull_mapCompIso_hom
    (x : (((A.map F).map G).coh R).E n) (i q) :
    ((pull R (A.mapCompIso F G).hom).f n x).val i q = x.val i q := by
  rw [(A.mapCompIso_hom_spot F G i).toRow.val_pull]
  simp

@[simp] lemma val_pull_mapCompIso_inv
    (x : ((A.map (F ⋙ G)).coh R).E n) (i q) :
    ((pull R (A.mapCompIso F G).inv).f n x).val i q = x.val i q := by
  rw [(A.mapCompIso_inv_spot F G i).toRow.val_pull]
  simp

end

section
variable {Q : Dᵒᵖ ⥤ Cx.{z}}

/-- Cochains comparison along a functor, e.g. base change. -/
def cohAlong (α : NatX P (F.op ⋙ Q)) : A.coh P ⟶ₖ (A.map F).coh Q :=
  (A.cohMapIso F Q).inv.comp (A.cohNat α)

variable (α : NatX P (F.op ⋙ Q))

@[simp] lemma val_cohAlong (x : (A.coh P).E n) (i q) :
    ((A.cohAlong F α).f n x).val i q =
      (α.app (op (A.X i))).f q (x.val i q) := rfl

lemma cohAlong_eq :
    A.cohAlong F α = (A.cohMapIso F Q).inv.comp (A.cohNat α) := rfl

lemma cohMapIso_cohAlong :
    (A.cohMapIso F Q).hom.comp (A.cohAlong F α) = A.cohNat α := rfl

lemma cohAlong_naturality {A : Cell C} (f : A ⟶ B) :
    (pull Q (mapMap F f)).comp (B.cohAlong F α) = (A.cohAlong F α).comp (pull P f) := by
  ext; simp [val_pull, act_mapZ, act_nat_apply]

lemma cohAlong_pre {P' : Cᵒᵖ ⥤ Cx} (g : NatX P' P) :
    (A.cohAlong F α).comp (A.cohNat g) = A.cohAlong F (α.comp g) := rfl

lemma cohAlong_post {Q' : Dᵒᵖ ⥤ Cx} (g : NatX Q Q') :
    ((A.map F).cohNat g).comp (A.cohAlong F α) =
      A.cohAlong F ((g.whisker F.op).comp α) := rfl

lemma cohAlong_trans {F' : C ⥤ D} (τ : F' ⟶ F)
    (α' : NatX P (F'.op ⋙ Q))
    (h : ∀ X, (Q.map (τ.app X).op).comp (α.app (op X)) = α'.app (op X)) :
    (pull Q (A.mapTrans τ)).comp (A.cohAlong F α) = A.cohAlong F' α' := by
  ext; simp [← h]

lemma cohAlong_comp {R : Eᵒᵖ ⥤ Cx.{t}}
    (G : D ⥤ E) (β : NatX Q (G.op ⋙ R))
    (γ : NatX P ((F ⋙ G).op ⋙ R))
    (h : ∀ X, (β.app (op (F.obj X))).comp (α.app (op X)) = γ.app (op X)) :
    (pull R (A.mapCompIso F G).hom).comp
        (((A.map F).cohAlong G β).comp (A.cohAlong F α)) =
      A.cohAlong (F ⋙ G) γ := by
  ext; simp [← h]


lemma cohAlong_comp_trans {R : Eᵒᵖ ⥤ Cx.{t}}
    (G : D ⥤ E) (β : NatX Q (G.op ⋙ R))
    (H : C ⥤ E) (γ : NatX P (H.op ⋙ R)) (τ : H ⟶ F ⋙ G)
    (h : ∀ X, (R.map (τ.app X).op).comp
      ((β.app (op (F.obj X))).comp (α.app (op X))) = γ.app (op X)) :
    (pull R (A.mapTrans τ ≫ (A.mapCompIso F G).hom)).comp
        (((A.map F).cohAlong G β).comp (A.cohAlong F α)) =
      A.cohAlong H γ := by
  ext; simp [← h]

end

lemma cohAlong_id (α : NatX P ((𝟭 C).op ⋙ Q)) (β : NatX P Q)
    (h : ∀ X, α.app (op X) = β.app (op X)) :
    (pull Q A.mapIdIso.inv).comp (A.cohAlong (𝟭 C) α) = A.cohNat β := by
  ext; simp [h]

/-! ## Scalars -/

variable {A} {R S : Type*} [Ring R] [Ring S] [ScalarF R P]

section
local instance : SMul R ((A.coh P).E n) := ⟨fun r x =>
  ⟨fun i q => r • x.val i q, fun i q h => by simp [x.supp i q h]⟩⟩

private lemma vsmul (r : R) (x : (A.coh P).E n) (i q) :
    (r • x).val i q = r • x.val i q := rfl

instance scalar : (A.coh P).Scalar R where
  inst n := {
    one_smul := by intros; ext; simp [vsmul]
    mul_smul := by intros; ext; simp [vsmul, mul_smul]
    smul_add := by intros; ext; simp [vsmul, smul_add]
    smul_zero := by intros; ext; simp [vsmul]
    add_smul := by intros; ext; simp [vsmul, add_smul]
    zero_smul := by intros; ext; simp [vsmul] }
  d_smul _ r x := by
    ext
    simp [vsmul, val_d, (act_linear P R _).map_smul,
      smul_add, Finset.smul_sum, smul_comm _ r]

end

@[simp] lemma val_smul (r : R) (x : (A.coh P).E n) (i q) :
    (r • x).val i q = r • x.val i q := rfl

instance [ScalarF S P] [∀ X n, SMulCommClass R S ((P.obj X).E n)] :
    SMulCommClass R S ((A.coh P).E n) :=
  ⟨fun r s _ => by ext; simp [smul_comm r s]⟩

instance [ScalarF S P] [SMul R S] [∀ X n, IsScalarTower R S ((P.obj X).E n)] :
    IsScalarTower R S ((A.coh P).E n) :=
  ⟨fun r s _ => by ext; simp [smul_assoc]⟩

section
variable (P) (R)
/-- Linear over presheaf scalars. -/
lemma pull_linear (f : A ⟶ B) : (pull P f).Linear R := by
  intro n r x; ext
  simp [val_pull, (act_linear P R _).map_smul, Finset.smul_sum]
end

lemma cohNat_semilinear [ScalarF S Q] {σ : R →+* S} {α : NatX P Q} (h : α.Semilinear σ) :
    (A.cohNat α).Semilinear σ := by
  intro n r x; ext; simp [(h _).map_smul]

lemma cohNat_linear [ScalarF R Q] {α : NatX P Q} (h : α.Linear R) :
    (A.cohNat α).Linear R :=
  cohNat_semilinear (σ := RingHom.id R) h

variable (A)

lemma cohMapIso_linear (Q : Dᵒᵖ ⥤ Cx) (S : Type*) [Ring S] [ScalarF S Q] :
    (A.cohMapIso F Q).hom.Linear S := by intro n s x; ext; simp

lemma cohMapIso_inv_linear (Q : Dᵒᵖ ⥤ Cx) (S : Type*) [Ring S] [ScalarF S Q] :
    (A.cohMapIso F Q).inv.Linear S := by intro n s x; ext; simp

lemma cohAlong_semilinear {Q : Dᵒᵖ ⥤ Cx} [ScalarF S Q] {σ : R →+* S}
    {α : NatX P (F.op ⋙ Q)} (h : α.Semilinear σ) :
    (A.cohAlong F α).Semilinear σ :=
  (A.cohMapIso_inv_linear F Q S).semi.comp (cohNat_semilinear h)

lemma cohAlong_linear {Q : Dᵒᵖ ⥤ Cx} [ScalarF R Q]
    {α : NatX P (F.op ⋙ Q)} (h : α.Linear R) :
    (A.cohAlong F α).Linear R :=
  A.cohAlong_semilinear F (σ := RingHom.id R) h

attribute [local implicit_reducible] cohFunctor

/-- If using scalar actions with `cohFunctor`, consider
`attribute [local implicit_reducible] Cell.cohFunctor`. -/
instance : ScalarF R (cohFunctor P) where
  scalar A := scalar (A := A.unop) (P := P)
  linear f := pull_linear P R f.unop

end Cell

namespace Cx.NatX

attribute [local implicit_reducible] Cell.cohFunctor

/-- Lift to cell cochains as natural transformation. -/
def cell (α : NatX P Q) : NatX (Cell.cohFunctor P) (Cell.cohFunctor Q) where
  app A := A.unop.cohNat α
  naturality f := Cell.cohNat_naturality α f.unop

lemma cell_app (α : NatX P Q) (A : (Cell C)ᵒᵖ) :
    α.cell.app A = A.unop.cohNat α := rfl

@[simp] lemma cell_id : (id P).cell = id _ := rfl
@[simp] lemma cell_comp {R : Cᵒᵖ ⥤ Cx} (β : NatX Q R) (α : NatX P Q) :
    (β.comp α).cell = β.cell.comp α.cell := rfl

variable {R S : Type*} [Ring R] [Ring S] [ScalarF R P] {α : NatX P Q}

lemma Linear.cell [ScalarF R Q] (h : α.Linear R) : α.cell.Linear R :=
  fun _ => Cell.cohNat_linear h

lemma Semilinear.cell [ScalarF S Q] {σ : R →+* S} (h : α.Semilinear σ) :
    α.cell.Semilinear σ :=
  fun _ => Cell.cohNat_semilinear h

end Cx.NatX
end OAI.NumberTheory.Transcendence
