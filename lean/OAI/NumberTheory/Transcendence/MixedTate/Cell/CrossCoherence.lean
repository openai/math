module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Cross
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Monoidal

/-!
# External products: associativity, braiding and units

Coherence between tensoring cells and pairing their cochains.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Prod
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence.Cx.Cross
open Cell Opposite
open ZArrow

universe v₁ u₁ v₂ u₂ v₃ u₃ v₁₂ u₁₂ v₂₃ u₂₃ v u

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
  {CD : Type u₁₂} [Category.{v₁₂} CD] {DE : Type u₂₃} [Category.{v₂₃} DE]
  {R : Type u} [Category.{v} R]

section
variable {F : C × D ⥤ CD} {G : D × E ⥤ DE} {L : CD × E ⥤ R} {N : C × DE ⥤ R}
  {P : Cᵒᵖ ⥤ Cx} {Q : Dᵒᵖ ⥤ Cx} {S : Eᵒᵖ ⥤ Cx}
  {PQ : CDᵒᵖ ⥤ Cx} {QS : DEᵒᵖ ⥤ Cx} {T : Rᵒᵖ ⥤ Cx}

def Assoc (p : Cross F P Q PQ) (q : Cross L PQ S T)
    (r : Cross G Q S QS) (s : Cross N P QS T) (e : Cell.Assoc F G L N) : Prop :=
  ∀ X Y Z, (p.app X Y).Assoc (q.app _ Z) (r.app Y Z)
    ((s.app X _).post (T.map (e.iso X Y Z).hom.op))

variable {p : Cross F P Q PQ} {q : Cross L PQ S T}
    {r : Cross G Q S QS} {s : Cross N P QS T} {e : Cell.Assoc F G L N}

lemma Assoc.cell (h : p.Assoc q r s e) (A : Cell C) (B : Cell D) (H : Cell E) :
    (p.cell A B).Assoc (q.cell _ H) (r.cell B H)
      ((s.cell A _).post (pull T (e.lift A B H).hom)) := by
  intro i j k ij jk n hij hjk hn x y z
  apply coh_ext'
  rintro ⟨⟨a,b⟩,c⟩ m hm
  simp only [tensor_deg] at hm
  obtain ⟨u,hu⟩ : ∃ u, A.deg a + u = i := ⟨i - A.deg a, by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, B.deg b + v = j := ⟨j - B.deg b, by omega⟩
  obtain ⟨w,hw⟩ : ∃ w, H.deg c + w = k := ⟨k - H.deg c, by omega⟩
  have he : u+v+w=m := by omega
  have he' : u+(v+w)=m := by omega
  rw [Pairing.post_f_apply, (e.hom_spot A B H a b c).toRow.val_pull,
    q.val_cell_right _ _ _ _ _ hw he,
    p.val_cell' _ _ _ _ _ hu rfl,
    s.val_cell' _ _ _ _ _ hu he',
    r.val_cell' _ _ _ _ _ hv rfl]
  simp
  rw [h _ _ _ rfl rfl he]
  simp [mul_add, add_mul, sign_add, ← mul_smul]
  congr 1
  ac_rfl
end

variable {F : C × D ⥤ E} {G : D × C ⥤ E}
  {P : Cᵒᵖ ⥤ Cx} {Q : Dᵒᵖ ⥤ Cx} {S : Eᵒᵖ ⥤ Cx}

section
variable (t : Cross G Q P S) (e : Cell.Braid F G)

/-- Opposite pairing. -/
def braid : Cross F P Q S where
  app X Y := (t.app Y X).flip.post (S.map (e.iso X Y).hom.op)
  naturality f g := by
    intro i j k h x y
    rw [Pairing.post_f_apply, Pairing.post_f_apply, ← (t.naturality g f).flip]
    exact square_f_apply (by
      rw [← comp_eq, ← comp_eq, ← S.map_comp, ← S.map_comp, ← op_comp, ← op_comp, e.naturality]) _

@[simp] lemma braid_app (X Y) :
    (t.braid e).app X Y = (t.app Y X).flip.post (S.map (e.iso X Y).hom.op) := rfl

@[simp] lemma cell_braid (A : Cell C) (B : Cell D) :
    (t.braid e).cell A B =
      (t.cell B A).flip.post (pull S (e.lift A B).hom) := by
  apply Pairing.ext
  intro i j k h x y
  apply coh_ext'
  rintro ⟨a,b⟩ m hm
  simp only [tensor_deg] at hm
  obtain ⟨u,hu⟩ : ∃ u, A.deg a + u = i := ⟨i - A.deg a, by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, B.deg b + v = j := ⟨j - B.deg b, by omega⟩
  have he : u+v=m := by omega
  have he' : v+u=m := by omega
  rw [Pairing.post_f_apply, (e.hom_spot A B a b).toRow.val_pull, Pairing.flip_f_apply,
    Cell.val_zsmul, (t.braid e).val_cell' _ _ _ _ _ hu he, t.val_cell' _ _ _ _ _ hv he']
  subst i j
  simp [add_mul, mul_add, sign_add, ← mul_smul]
  congr 1
  rw [mul_comm v]
  simp only [mul_assoc]
  rw [← mul_assoc _ _ (sign (u * B.deg b) * _), sign_mul_self, one_mul,
    mul_comm (sign (u*v)), ← mul_assoc (sign (A.deg a * v)), sign_mul_self, one_mul]

end

section

attribute [local implicit_reducible] CategoryTheory.Prod.sectL CategoryTheory.Prod.sectR
attribute [local simp] functor_comp_obj functor_op_obj_op Cell.sectL_obj Cell.sectR_obj

variable (t : Cross F P Q S) {X : C} {Y : D}

lemma cell_single_left (x : (P.obj (op X)).E 0)
    (α : NatX Q ((sectR X D ⋙ F).op ⋙ S))
    (h : ∀ (Y : D) (j : ℤ) y, (t.app X Y).f (zero_add j) x y = (α.app _).f j y)
    (B : Cell D) {j : ℤ} (y : (B.coh Q).E j) :
    (t.cell (Cell.single X) B).f (zero_add j) ((cohSingleIso P X).inv.f 0 x) y =
      (pull S (tensorSingleLeft F X B).hom).f j ((B.cohAlong _ α).f j y) := by
  ext ⟨⟨⟩,b⟩ m
  rw [(tensorSingleLeft_hom_spot F X B b).toRow.val_pull,
    t.val_cell' _ _ _ _ _ (zero_add 0) (zero_add m)]
  simp [h]

lemma cell_single_right (y : (Q.obj (op Y)).E 0)
    (α : NatX P ((sectL C Y ⋙ F).op ⋙ S))
    (h : ∀ (X : C) (i : ℤ) x, (t.app X Y).f (add_zero i) x y = (α.app _).f i x)
    (A : Cell C) {i : ℤ} (x : (A.coh P).E i) :
    (t.cell A (Cell.single Y)).f (add_zero i) x ((cohSingleIso Q Y).inv.f 0 y) =
      (pull S (tensorSingleRight F A Y).hom).f i ((A.cohAlong _ α).f i x) := by
  ext ⟨a,⟨⟩⟩ m
  rw [(tensorSingleRight_hom_spot F A Y a).toRow.val_pull,
    t.val_cell_right _ _ _ _ _ (zero_add 0) (add_zero m)]
  simp [h]

end

/-! ### Specialization to monoidal categories -/

variable [MonoidalCategory C]
open MonoidalCategory
local notation "Ten" => MonoidalCategory.tensor C

abbrev MonCross (P : Cᵒᵖ ⥤ Cx) := Cross Ten P P P

variable (t : MonCross P)

def cellMon : MonCross (cohFunctor P) := t.cellCross

@[simp] lemma cellMon_app (A B : Cell C) :
    t.cellMon.app A B = t.cell A B := rfl

/-- Cross product has unit u. -/
structure IsUnit (u : (P.obj (op (𝟙_ C))).E 0) : Prop where
  cycle : (P.obj (op (𝟙_ C))).Cycle u
  left (Y : C) {j : ℤ} (y) :
    (t.app (𝟙_ C) Y).f (zero_add j) u y = (P.map (λ_ Y).hom.op).f j y
  right (X : C) {i : ℤ} (x) :
    (t.app X (𝟙_ C)).f (add_zero i) x u = (P.map (ρ_ X).hom.op).f i x

def IsAssoc : Prop := t.Assoc t t t monoidalAssoc

def Comm [BraidedCategory C] : Prop := t = t.braid monoidalBraid

variable {t} {u : (P.obj (op (𝟙_ C))).E 0}

lemma IsUnit.leftH (h : t.IsUnit u) (Y : C) {j : ℤ} (y : (P.obj (op Y)).H j) :
    (t.app (𝟙_ C) Y).H (zero_add j) ((P.obj _).cl u) y =
      (P.map (λ_ Y).hom.op).H j y := by
  obtain ⟨y,hy,rfl⟩ := cl_surj y
  rw [Pairing.H_cl _ _ h.cycle hy, h.left, Hom.H_cl _ hy]
  rfl

lemma IsUnit.rightH (h : t.IsUnit u) (X : C) {i : ℤ} (x : (P.obj (op X)).H i) :
    (t.app X (𝟙_ C)).H (add_zero i) x ((P.obj _).cl u) =
      (P.map (ρ_ X).hom.op).H i x := by
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  rw [Pairing.H_cl _ _ hx h.cycle, h.right, Hom.H_cl _ hx]
  rfl

attribute [local simp] monoidal_tensor_obj

lemma IsUnit.cell (h : t.IsUnit u) :
    t.cellMon.IsUnit ((cohSingleIso P _).inv.f 0 u) where
  cycle := h.cycle.map _
  left Y j y := by
    change (t.cell _ _).f _ _ _ = (pull P (λ_ Y).hom).f j y
    ext ⟨⟨⟩,b⟩ m
    erw [(leftUnitor_hom_spot Y b).toRow.val_pull, t.val_cell' _ _ _ _ _ (zero_add 0) (zero_add m)]
    rw [cohSingleIso_inv_apply P u (), zero_mul, sign_zero, one_smul, act_of]
    exact h.left ..
  right X i x := by
    change (t.cell _ _).f _ _ _ = (pull P (ρ_ X).hom).f i x
    ext ⟨a,⟨⟩⟩ m
    erw [(rightUnitor_hom_spot X a).toRow.val_pull, t.val_cell_right _ _ _ _ _ (zero_add 0) (add_zero m)]
    rw [cohSingleIso_inv_apply P u (), tensorUnit_deg, mul_zero, sign_zero, one_smul, act_of]
    exact h.right ..

lemma IsAssoc.cell (h : t.IsAssoc) : t.cellMon.IsAssoc :=
  Assoc.cell h

lemma cellMon_braid [BraidedCategory C] (t : MonCross P) :
    (t.braid monoidalBraid).cellMon = t.cellMon.braid monoidalBraid := by
  apply Cross.ext
  funext A B
  exact cell_braid ..

lemma Comm.cell [BraidedCategory C] (h : t.Comm) : t.cellMon.Comm :=
  (congrArg cellMon h).trans (cellMon_braid t)

end OAI.NumberTheory.Transcendence.Cx.Cross
