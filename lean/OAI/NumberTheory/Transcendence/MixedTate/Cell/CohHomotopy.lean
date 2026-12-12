module

public import OAI.NumberTheory.Transcendence.Geo.Cx.ConeF
public import OAI.NumberTheory.Transcendence.Geo.Cx.Path
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CrossCoherence

/-!
# Natural homotopies and cells

Natural homotopies extend to cell cohomology. Similarly for
homotopies between external products.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.Cx
open Cell ZArrow

universe u v w
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

namespace HomotopyF
variable {P Q : Cᵒᵖ ⥤ Cx.{u}} {f g : P ⟶ Q} (H : HomotopyF f g)
  (A : Cell C)

lemma naturalityZ {X Y : C} (a : X ⟶ℤ Y) {i : ℤ} (x : (P.obj (op Y)).E i) :
    (H.app (op X)).s i ((act P a).f i x) =
      (act Q a).f _ ((H.app (op Y)).s i x) := by
  induction a using FreeAbelianGroup.induction_on <;> simp_all [naturality]

def cs (n : ℤ) : (A.coh P).E n →+ (A.coh Q).E (n-1) where
  toFun x :=
    ⟨fun i p => sign (A.deg i) • (Q.obj _).reindex (add_sub_cancel_right p 1)
        ((H.app (op (A.X i))).s (p+1) (x.val i (p+1))),
      fun i p h => by rw [x.supp _ _ (by omega)]; simp⟩
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [smul_add]

lemma val_cs {n : ℤ} (x : (A.coh P).E n) (i p) :
    (H.cs A n x).val i p =
      sign (A.deg i) • (Q.obj _).reindex (add_sub_cancel_right p 1)
        ((H.app (op (A.X i))).s (p+1) (x.val i (p+1))) := rfl

lemma val_cs' {n : ℤ} (x : (A.coh P).E n) (i p) :
    (H.cs A n x).val i (p-1) =
      sign (A.deg i) • (H.app (op (A.X i))).s p (x.val i p) := by
  have H₁ {q r : ℤ} (e : r-1=q) :
      (H.cs A n x).val i q =
        sign (A.deg i) • (Q.obj _).reindex e ((H.app _).s r (x.val i r)) := by
    obtain rfl : r=q+1 := by omega
    rfl
  rw [H₁ rfl, reindex_refl]

def cell : Homotopy (A.cohTrans f) (A.cohTrans g) where
  s := H.cs A
  s_d {n m} h x := by
    ext i p
    rw [val_cs, val_d' _ _ _ rfl, val_sub, val_reindex,
      val_d' _ _ _ (sub_add_cancel p 1), val_cs']
    simp [Homotopy.s_d, naturalityZ, smul_add, Finset.smul_sum]
    rw [sub_add_eq_sub_sub_swap, sub_eq_add_neg _ (∑ _, _), add_comm _ (-_), ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : A.deg i = A.deg j + 1
    · simp [val_cs, e]
    · simp [A.d_deg _ _ e]

lemma val_cell {n : ℤ} (x : (A.coh P).E n) (i p) :
    ((H.cell A).s n x).val i p =
      sign (A.deg i) • (Q.obj _).reindex (add_sub_cancel_right p 1)
        ((H.app (op (A.X i))).s (p+1) (x.val i (p+1))) := rfl

lemma val_cell' {n : ℤ} (x : (A.coh P).E n) (i p) :
    ((H.cell A).s n x).val i (p-1) =
      sign (A.deg i) • (H.app (op (A.X i))).s p (x.val i p) := H.val_cs' ..

variable {A} {B : Cell C}

lemma cell_naturality (k : A ⟶ B) {n : ℤ} (x : (B.coh P).E n) :
    (H.cell A).s n ((pull P k).f n x) =
      (pull Q k).f _ ((H.cell B).s n x) := by
  ext i p
  simp [val_cell, val_pull, Finset.smul_sum, naturalityZ]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : A.deg i = B.deg j
  · rw [e]
  · simp [k.f_deg _ _ e]

lemma cell_linear (R : Type*) [Ring R] [ScalarF R P] [ScalarF R Q]
    (h : ∀ X, (H.app X).Linear R) :
    (H.cell A).Linear R := by
  intro n r x
  ext i p
  simp [val_cell]
  rw [h, reindex_smul, smul_comm]

end HomotopyF

open scoped CategoryTheory.Prod

def pathCellHomotopy (P : Cᵒᵖ ⥤ Cx.{u}) : HomotopyF (pathF.π₁ P) (pathF.π₂ P) where
  app _ := path.homotopy _
  naturality _ _ _ := rfl

@[simp] lemma pathCellHomotopy_app (P : Cᵒᵖ ⥤ Cx.{u}) (X) :
    (pathCellHomotopy P).app X = path.homotopy _ := rfl

namespace Cross

variable {F : C × D ⥤ E} {P : Cᵒᵖ ⥤ Cx.{u}} {Q : Dᵒᵖ ⥤ Cx.{v}} {S : Eᵒᵖ ⥤ Cx.{w}}

/-- A natural pairing homotopy. -/
@[ext] structure Homotopy (p q : Cross F P Q S) where
  app (X Y) : Pairing.Homotopy (p.app X Y) (q.app X Y)
  naturality {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    (app X' Y').Maps (app X Y) (P.map f.op) (Q.map g.op)
      (S.map (F.map (f ×ₘ g)).op)

namespace Homotopy
variable {p q t : Cross F P Q S}

def ofEq (e : p = q) : Homotopy p q where
  app _ _ := .ofEq (by rw [e])
  naturality _ _ := by intro i j k h x y; simp

@[simps app] def symm (H : Homotopy p q) : Homotopy q p where
  app X Y := (H.app X Y).symm
  naturality f g := (H.naturality f g).symm

@[simps app] def trans (H : Homotopy p q) (J : Homotopy q t) : Homotopy p t where
  app X Y := (H.app X Y).trans (J.app X Y)
  naturality f g := (H.naturality f g).trans (J.naturality f g)

def ofPairingF (H : PairingF.Homotopy p.toPairingF q.toPairingF) :
    Homotopy p q where
  app X Y := H.app (op (X,Y))
  naturality f g := H.naturality (f ×ₘ g).op

def toPairingF (H : Homotopy p q) : PairingF.Homotopy p.toPairingF q.toPairingF where
  app a := H.app a.unop.1 a.unop.2
  naturality f := H.naturality f.unop.1 f.unop.2

variable (H : Homotopy p q) (A : Cell C) (B : Cell D)

@[simps app] def toPath : Cross F P Q (pathF S) where
  app X Y := (H.app X Y).toPath
  naturality f g := (H.naturality f g).toPath (p.naturality f g) (q.naturality f g)

lemma postCell₁ :
    (H.toPath.cell A B).post ((tensor F A B).cohTrans (pathF.π₁ S)) = p.cell A B :=
  (H.toPath.cell_post (.ofNatTrans _)).symm

lemma postCell₂ :
    (H.toPath.cell A B).post ((tensor F A B).cohTrans (pathF.π₂ S)) = q.cell A B :=
  (H.toPath.cell_post (.ofNatTrans _)).symm

/-- Pairing homotopy on cells. -/
def cell : Pairing.Homotopy (p.cell A B) (q.cell A B) :=
  (Pairing.Homotopy.ofEq (H.postCell₁ A B).symm).trans
    ((Pairing.Homotopy.postCompose _ ((pathCellHomotopy S).cell _)).trans
      (.ofEq (H.postCell₂ A B)))

variable {A B} {i j k : ℤ}

lemma cell_s (e : i+j-1=k) (x : (A.coh P).E i) (y : (B.coh Q).E j) :
    (H.cell A B).s e x y =
      ((tensor F A B).coh S).reindex (by omega)
        (((pathCellHomotopy S).cell _).s (k+1) ((H.toPath.cell A B).f (by omega) x y)) := by
  simp [cell]

lemma val_cell {l m n : ℤ} (e : i+j-1=k) (x : (A.coh P).E i) (y : (B.coh Q).E j)
    (a : A.ι) (b : B.ι) (hl : A.deg a + l = i) (hn : l+m-1=n) :
    ((H.cell A B).s e x y).val (a,b) n =
      sign (A.deg a + B.deg b + l * B.deg b) •
        (H.app _ _).s hn (x.val a l) (y.val b m) := by
  rw [cell_s, val_reindex, HomotopyF.val_cell,
    H.toPath.val_cell' _ _ _ _ _ hl (show l+m=n+1 by omega)]
  simp [sign_add, mul_smul]

lemma cell_naturality {A' : Cell C} {B' : Cell D} (f : A ⟶ A') (g : B ⟶ B') :
    (H.cell A' B').Maps (H.cell A B) (pull P f) (pull Q g) (pull S (tensorMap F f g)) := by
  intro i j k e x y
  rw [cell_s, cell_s, ← H.toPath.cell_naturality, HomotopyF.cell_naturality]
  simp

def cellCross : Homotopy p.cellCross q.cellCross where
  app := H.cell
  naturality := H.cell_naturality

variable (R : Type*) [Ring R] [ScalarF R P] [ScalarF R Q] [ScalarF R S]

def Bilinear : Prop := ∀ X Y, (H.app X Y).Bilinear R

variable {H R}

lemma Bilinear.cell (h : H.Bilinear R) : (H.cell A B).Bilinear R := by
  constructor <;> intro i j k e r x y <;>
    ext ⟨a,b⟩ n <;>
    obtain ⟨l,hl⟩ : ∃ l, A.deg a + l = i := ⟨i - A.deg a, by omega⟩ <;>
    have hn : l + (n+1-l)-1=n := (by omega) <;>
    rw [H.val_cell e _ _ a b hl hn, val_smul, val_smul, H.val_cell e _ _ a b hl hn]
  · rw [(h _ _).left, smul_comm]
  · rw [(h _ _).right, smul_comm]

end Homotopy

section
variable [MonoidalCategory C] [BraidedCategory C]

/-- Commutative up to a natural pairing homotopy. -/
def CommUpTo (t : MonCross P) : Prop := Nonempty (Homotopy t (t.braid monoidalBraid))

variable {t : MonCross P}

lemma Comm.upTo (h : t.Comm) : t.CommUpTo := ⟨.ofEq h⟩

lemma CommUpTo.cell (h : t.CommUpTo) : t.cellMon.CommUpTo := by
  obtain ⟨H⟩ := h
  unfold CommUpTo
  rw [← cellMon_braid]
  exact ⟨H.cellCross⟩

open MonoidalCategory BraidedCategory

lemma CommUpTo.H (h : t.CommUpTo) (X Y : C) {i j k : ℤ} (e : i+j=k)
    (x : (P.obj (op X)).H i) (y : (P.obj (op Y)).H j) :
    (t.app X Y).H e x y =
      sign (i*j) • (P.map (β_ X Y).hom.op).H k
        ((t.app Y X).H (by omega) y x) := by
  obtain ⟨H⟩ := h
  rw [(H.app X Y).H_eq, braid_app, Pairing.post_H_apply, Pairing.flip_H_apply, map_zsmul]
  rfl

end
end Cross
end OAI.NumberTheory.Transcendence.Cx
