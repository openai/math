module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Tensor
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps

/-!
# External products on cell cohomology

`Cx.Cross F P Q R` is a natural family of pairings, lying over
a bifunctor F on the source categories of the presheaf complexes.
It extends to a family of pairings `Cross.cell` on cells with the
usual Koszul rule.

See `Cross.val_cell`, `Cross.val_cell'` and variants. See also
`Cross.cell_along` (compatibility across different functors).
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite
open scoped CategoryTheory.Prod

namespace OAI.NumberTheory.Transcendence.Cx

open ZArrow Cell

universe u v w

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Natural external product over a bifunctor. -/
@[ext] structure Cross (F : C × D ⥤ E) (P : Cᵒᵖ ⥤ Cx.{u})
    (Q : Dᵒᵖ ⥤ Cx.{v}) (R : Eᵒᵖ ⥤ Cx.{w}) where
  app (X : C) (Y : D) :
    Pairing (P.obj (op X)) (Q.obj (op Y)) (R.obj (op (F.obj (X,Y))))
  naturality {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    (app X' Y').Maps (app X Y)
      (P.map f.op) (Q.map g.op) (R.map (F.map (f ×ₘ g)).op)

namespace Cross

variable {F : C × D ⥤ E} {P : Cᵒᵖ ⥤ Cx.{u}} {Q : Dᵒᵖ ⥤ Cx.{v}} {R : Eᵒᵖ ⥤ Cx.{w}}
  (t : Cross F P Q R)
  {X X' : C} {Y Y' : D} {A A' : Cell C} {B B' : Cell D}
  {i j k p q r : ℤ}

lemma naturalityZ (f : X ⟶ℤ X') (g : Y ⟶ℤ Y') :
    (t.app X' Y').Maps (t.app X Y)
      (act P f) (act Q g) (act R (tensorZ F f g)) := by
  intro i j k h x y
  induction f using FreeAbelianGroup.induction_on <;> try solve | simp [*]
  induction g using FreeAbelianGroup.induction_on <;> simp_all
  exact t.naturality _ _ h x y

def cf (h : i+j=k) : (A.coh P).E i →+ (B.coh Q).E j →+ ((tensor F A B).coh R).E k :=
  biAdd (fun x y =>
    ⟨fun c r => sign ((i-A.deg c.1) * B.deg c.2) • (t.app _ _).f (by omega)
        (x.val c.1 (i-A.deg c.1)) (y.val c.2 (r-(i-A.deg c.1))),
      fun c r e => by
        simp only [tensor_deg] at e
        rw [y.supp _ _ (by omega)]
        simp⟩)
    (by intros; ext; simp [smul_add]) (by intros; ext; simp [smul_add])

section
variable (h : i+j=k) (x : (A.coh P).E i) (y : (B.coh Q).E j)
    (a : A.ι) (b : B.ι)

lemma val_cf_left (hp : A.deg a + p = i) (hr : p+q=r) :
    (t.cf h x y).val (a,b) r =
      sign (p*B.deg b) • (t.app _ _).f hr (x.val a p) (y.val b q) := by
  obtain rfl : p = i-A.deg a := by omega
  obtain rfl : q = r-(i-A.deg a) := by omega
  rfl

lemma val_cf_right (hq : B.deg b + q = j) (hr : p+q=r) :
    (t.cf h x y).val (a,b) r =
      sign (p*B.deg b) • (t.app _ _).f hr (x.val a p) (y.val b q) := by
  by_cases hp : A.deg a + p = i
  · exact t.val_cf_left h x y a b hp hr
  · rw [(t.cf h x y).supp _ _ (by simp only [tensor_deg]; omega), x.supp _ _ hp]
    simp

/-- Matrix identity, useful also for the differential. The right-hand
degree hypothesis alone determines the sign. -/
lemma tensorZ_apply (f : ∀ a, X ⟶ℤ A.X a) (g : ∀ b, Y ⟶ℤ B.X b)
    (s : ℤ) (hs : ∀ b, B.deg b ≠ s → g b = 0)
    (hq : s + q = j) (hr : p+q=r) :
    (∑ c : A.ι × B.ι,
      (act R (tensorZ F (f c.1) (g c.2))).f r ((t.cf h x y).val c r)) =
      sign (p*s) • (t.app _ _).f hr
        (∑ a, (act P (f a)).f p (x.val a p))
        (∑ b, (act Q (g b)).f q (y.val b q)) := by
  rw [Fintype.sum_prod_type]
  rw [map_sum ((t.app X Y).f hr), AddMonoidHom.finsetSum_apply]
  simp only [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : B.deg b = s
  · subst s
    rw [t.val_cf_right _ _ _ _ _ hq hr, map_zsmul]
    congr 1
    exact t.naturalityZ _ _ hr _ _
  · simp [hs b hb]

lemma cf_leibniz {i' j' k' : ℤ} (hi : i+1=i') (hj : j+1=j') (hk : k+1=k') :
    ((tensor F A B).coh R).d hk (t.cf h x y) =
      t.cf (by omega) ((A.coh P).d hi x) y +
        sign i • t.cf (by omega) x ((B.coh Q).d hj y) := by
  apply coh_ext'
  rintro ⟨a,b⟩ r' he
  simp only [tensor_deg] at he
  obtain ⟨p,hp⟩ : ∃ p, A.deg a + p = i := ⟨i-A.deg a, by omega⟩
  obtain ⟨q,hq⟩ : ∃ q, B.deg b + q = j := ⟨j-B.deg b, by omega⟩
  have hr : p+q+1=r' := by omega
  have hr₁ : p+1+q=r' := by omega
  have hr₂ : p+(q+1)=r' := by omega
  have hd₁ (c) (h : B.deg c ≠ B.deg b) : delta B.X b c = 0 :=
    delta_of_ne _ (ne_of_apply_ne _ (Ne.symm h))
  have hd₂ (c) (h : B.deg c ≠ B.deg b - 1) : B.d b c = 0 :=
    B.d_deg _ _ (by omega)
  rw [val_d' hk _ _ hr, val_cf_left _ _ _ _ _ _ hp rfl,
    val_add, val_zsmul,
    val_cf_right _ _ _ _ _ _ hq hr₁, val_cf_left _ _ _ _ _ _ hp hr₂,
    val_d' hi _ _ rfl, val_d' hj _ _ rfl]
  simp only [tensor_d, tensor_deg, tensor_ι, tensor_X, map_add, Cx.add_f,
    AddMonoidHom.add_apply, Finset.sum_add_distrib]
  rw [t.tensorZ_apply h x y _ _ _ hd₁ hq hr₁,
      t.tensorZ_apply h x y _ _ _ hd₂ (by omega) hr₂]
  rw [map_zsmul, Pairing.leibniz _ _ rfl rfl hr]
  rw [show sign i = sign (A.deg a + p) by rw [hp]]
  simp [Cell.parity, ← Finset.smul_sum, smul_add,
    add_mul, mul_sub, sign_add, sign_sub, ← mul_smul]
  ac_rfl

end

/-- Induced pairing on cells. -/
def cell (A : Cell C) (B : Cell D) :
    Pairing (A.coh P) (B.coh Q) ((tensor F A B).coh R) where
  f := t.cf
  leibniz h hi hj hk x y := cf_leibniz t h x y hi hj hk

section val
variable (h : i+j=k) (x : (A.coh P).E i) (y : (B.coh Q).E j)
    (a : A.ι) (b : B.ι)

lemma val_cell (r : ℤ) :
    ((t.cell A B).f h x y).val (a,b) r =
      sign ((i-A.deg a) * B.deg b) • (t.app _ _).f (by omega)
        (x.val a (i-A.deg a)) (y.val b (r-(i-A.deg a))) := rfl

lemma val_cell' (hp : A.deg a + p = i) (hr : p+q=r) :
    ((t.cell A B).f h x y).val (a,b) r =
      sign (p*B.deg b) • (t.app _ _).f hr (x.val a p) (y.val b q) :=
  t.val_cf_left h x y a b hp hr

lemma val_cell_right (hq : B.deg b + q = j) (hr : p+q=r) :
    ((t.cell A B).f h x y).val (a,b) r =
      sign (p*B.deg b) • (t.app _ _).f hr (x.val a p) (y.val b q) :=
  t.val_cf_right h x y a b hq hr

end val

lemma cell_naturality (f : A ⟶ A') (g : B ⟶ B') :
    (t.cell A' B').Maps (t.cell A B) (pull P f) (pull Q g) (pull R (tensorMap F f g)) := by
  intro i j k h x y
  ext ⟨a,b⟩ r
  obtain ⟨q,hq⟩ : ∃ q, B.deg b + q = j := ⟨j-B.deg b, by omega⟩
  rw [val_cell_right _ _ _ _ _ _ hq (sub_add_cancel r q)]
  exact t.tensorZ_apply h x y (f.f a) (g.f b) _
    (fun _ hb => g.f_deg _ _ (Ne.symm hb)) hq (sub_add_cancel r q)

def cellCross :
    Cross (tensorFunctor F) (cohFunctor P) (cohFunctor Q) (cohFunctor R) where
  app := t.cell
  naturality := t.cell_naturality

lemma cellCross_app : t.cellCross.app A B = t.cell A B := rfl

lemma cell_single (X : C) (Y : D) :
    (t.cell (Cell.single X) (Cell.single Y)).Maps (t.app X Y)
      (cohSingleIso P X).hom (cohSingleIso Q Y).hom
      ((cohSingleIso R _).hom.comp (pull R (tensorSingleIso F X Y).inv)) := by
  intro i j k h x y
  simp [val_pull, Fintype.sum_prod_type]
  rw [t.val_cell' h x y () () (zero_add i) h]
  simp

section scalar
variable (L : Type*) [Ring L] [ScalarF L R]

def LeftLinear [ScalarF L P] : Prop := ∀ X Y, (t.app X Y).LeftLinear L

def RightLinear [ScalarF L Q] : Prop := ∀ X Y, (t.app X Y).RightLinear L

def Bilinear [ScalarF L P] [ScalarF L Q] : Prop := ∀ X Y, (t.app X Y).Bilinear L

variable {t L}

lemma LeftLinear.cell [ScalarF L P] (h : t.LeftLinear L) :
    (t.cell A B).LeftLinear L := by
  intro i j k e r x y
  ext ⟨a,b⟩ q
  rw [val_cell, val_smul, val_smul, val_cell, h _ _]
  exact smul_comm _ _ _

lemma RightLinear.cell [ScalarF L Q] (h : t.RightLinear L) :
    (t.cell A B).RightLinear L := by
  intro i j k e r x y
  ext ⟨a,b⟩ q
  rw [val_cell, val_smul, val_smul, val_cell, h _ _]
  exact smul_comm _ _ _

lemma Bilinear.cell [ScalarF L P] [ScalarF L Q] (h : t.Bilinear L) :
    (t.cell A B).Bilinear L :=
  ⟨LeftLinear.cell fun X Y => (h X Y).left,
   RightLinear.cell fun X Y => (h X Y).right⟩

end scalar

universe u' v' w'

section coefficients
variable {P' : Cᵒᵖ ⥤ Cx.{u'}} {Q' : Dᵒᵖ ⥤ Cx.{v'}} {R' : Eᵒᵖ ⥤ Cx.{w'}}

def Maps (t' : Cross F P' Q' R') (α : NatX P P') (β : NatX Q Q') (γ : NatX R R') : Prop :=
  ∀ X Y, (t.app X Y).Maps (t'.app X Y) (α.app _) (β.app _) (γ.app _)

lemma Maps.cell {t : Cross F P Q R} {t' : Cross F P' Q' R'}
    {α : NatX P P'} {β : NatX Q Q'} {γ : NatX R R'} (h : t.Maps t' α β γ) :
    (t.cell A B).Maps (t'.cell A B) (A.cohNat α) (B.cohNat β)
      ((tensor F A B).cohNat γ) := by
  intro i j k e x y
  ext ⟨a,b⟩ r
  rw [val_cohNat, val_cell, val_cell, val_cohNat, val_cohNat, map_zsmul]
  exact congrArg (_ • ·) (h _ _ _ _ _)

def pre (α : NatX P' P) (β : NatX Q' Q) : Cross F P' Q' R where
  app X Y := (t.app X Y).pre (α.app _) (β.app _)
  naturality f g := by
    intro i j k e x y
    rw [Pairing.pre_f_apply, Pairing.pre_f_apply, t.naturality,
      α.naturality_apply, β.naturality_apply]

@[simp] lemma pre_app (α : NatX P' P) (β : NatX Q' Q) (X Y) :
    (t.pre α β).app X Y = (t.app X Y).pre (α.app _) (β.app _) := rfl

def post (γ : NatX R R') : Cross F P Q R' where
  app X Y := (t.app X Y).post (γ.app _)
  naturality f g := by
    intro i j k e x y
    rw [Pairing.post_f_apply, Pairing.post_f_apply, γ.naturality_apply, t.naturality]

@[simp] lemma post_app (γ : NatX R R') (X Y) :
    (t.post γ).app X Y = (t.app X Y).post (γ.app _) := rfl

@[simp] lemma cell_pre (α : NatX P' P) (β : NatX Q' Q) :
    (t.pre α β).cell A B = (t.cell A B).pre (A.cohNat α) (B.cohNat β) :=
  Pairing.ext (fun _ _ _ _ _ _ => rfl)

@[simp] lemma cell_post (γ : NatX R R') :
    (t.post γ).cell A B = (t.cell A B).post ((tensor F A B).cohNat γ) := by
  ext _ _ _ _ _ _ ⟨a,b⟩
  simp [val_cell]

end coefficients


attribute [local simp] Cell.functor_comp_obj Cell.functor_op_obj_op Cell.functor_prod_obj

section along
variable {C' D' E' : Type*} [Category* C'] [Category* D'] [Category* E']
  {U : C ⥤ C'} {V : D ⥤ D'} {W : E ⥤ E'} {G : C' × D' ⥤ E'}
  {P' : C'ᵒᵖ ⥤ Cx.{u'}} {Q' : D'ᵒᵖ ⥤ Cx.{v'}} {R' : E'ᵒᵖ ⥤ Cx.{w'}}

/-- General compatibility across a lax comparison of products. -/
lemma cell_along (t' : Cross G P' Q' R')
    (τ : U.prod V ⋙ G ⟶ F ⋙ W)
    (α : NatX P (U.op ⋙ P')) (β : NatX Q (V.op ⋙ Q')) (γ : NatX R (W.op ⋙ R'))
    (h : ∀ X Y, (t.app X Y).Maps (t'.app (U.obj X) (V.obj Y))
      (α.app _) (β.app _) ((R'.map (τ.app (X,Y)).op).comp (γ.app _))) :
    (t.cell A B).Maps (t'.cell (A.map U) (B.map V)) (A.cohAlong U α) (B.cohAlong V β)
      ((pull R' (tensorComparison A B τ)).comp ((tensor F A B).cohAlong W γ)) := by
  intro i j k e x y
  ext ⟨a,b⟩ r
  simp [((tensorComparison_spot A B τ (a,b)).toRow.val_pull), val_cell]
  exact congrArg (_ • ·) (h _ _ _ _ _)

end along

section whisker
variable {C' D' E' : Type*} [Category* C'] [Category* D'] [Category* E']

def whisker (U : C' ⥤ C) (V : D' ⥤ D) :
    Cross (U.prod V ⋙ F) (U.op ⋙ P) (V.op ⋙ Q) R where
  app X Y := t.app (U.obj X) (V.obj Y)
  naturality f g := t.naturality (U.map f) (V.map g)

@[simp] lemma whisker_app (U : C' ⥤ C) (V : D' ⥤ D) (X Y) :
    (t.whisker U V).app X Y = t.app (U.obj X) (V.obj Y) := rfl

lemma cell_whisker (U : C' ⥤ C) (V : D' ⥤ D) (A : Cell C') (B : Cell D') :
    ((t.whisker U V).cell A B).Maps (t.cell (A.map U) (B.map V))
      (A.cohMapIso U P).inv (B.cohMapIso V Q).inv
      (pull R (tensorMapMapIso U V F A B).hom) := by
  intro i j k e x y
  ext ⟨a,b⟩ r
  simp [(tensorMapMapIso_hom_spot U V F A B (a,b)).toRow.val_pull, val_cell]

lemma cell_mapTensor (W : E ⥤ E') {R' : E'ᵒᵖ ⥤ Cx.{w}}
    (t : Cross F P Q (W.op ⋙ R')) (t' : Cross (F ⋙ W) P Q R')
    (h : ∀ X Y, t.app X Y = t'.app X Y) :
    (t'.cell A B).post
        (((tensor F A B).cohMapIso W R').hom.comp (pull R' (mapTensorIso F W A B).hom)) =
      t.cell A B := by
  ext _ _ _ _ _ _ ⟨a,b⟩
  simp [(mapTensorIso_hom_spot F W A B (a,b)).toRow.val_pull, val_cell, h]

end whisker

section trans
variable {F' : C × D ⥤ E} (τ : F' ⟶ F)

def changeTarget : Cross F' P Q R where
  app X Y := (t.app X Y).post (R.map (τ.app _).op)
  naturality f g := by
    intro i j k e x y
    rw [Pairing.post_f_apply, Pairing.post_f_apply, ← t.naturality]
    exact square_f_apply (by
      rw [← comp_eq, ← comp_eq]
      rw [← R.map_comp, ← R.map_comp, ← op_comp, ← op_comp, τ.naturality]) _

@[simp] lemma changeTarget_app (X Y) :
    (t.changeTarget τ).app X Y = (t.app X Y).post (R.map (τ.app _).op) := rfl

@[simp] lemma cell_changeTarget :
    (t.changeTarget τ).cell A B =
      (t.cell A B).post (pull R (tensorTrans A B τ)) := by
  ext _ _ _ _ _ _ ⟨a,b⟩
  simp [(tensorTrans_spot A B τ (a,b)).toRow.val_pull, val_cell]

end trans

section PairingF
open CategoryTheory.Prod

def toPairingF : PairingF ((fst C D).op ⋙ P) ((snd C D).op ⋙ Q) (F.op ⋙ R) where
  app p := t.app p.unop.1 p.unop.2
  naturality f := t.naturality f.unop.1 f.unop.2

def ofPairingF (p : PairingF ((fst C D).op ⋙ P) ((snd C D).op ⋙ Q) (F.op ⋙ R)) :
    Cross F P Q R where
  app X Y := p.app (op (X,Y))
  naturality f g := p.naturality (f ×ₘ g).op

lemma toPairingF_app (p) :
    t.toPairingF.app p = t.app p.unop.1 p.unop.2 := rfl

lemma ofPairingF_app (p : PairingF ((fst C D).op ⋙ P)
    ((snd C D).op ⋙ Q) (F.op ⋙ R)) (X Y) :
    (ofPairingF p).app X Y = p.app (op (X,Y)) := rfl

@[simp] lemma of_toPairingF : ofPairingF t.toPairingF = t := rfl

@[simp] lemma to_ofPairingF (p : PairingF ((fst C D).op ⋙ P)
    ((snd C D).op ⋙ Q) (F.op ⋙ R)) :
    (ofPairingF p).toPairingF = p := rfl

end PairingF

end Cross
end OAI.NumberTheory.Transcendence.Cx
