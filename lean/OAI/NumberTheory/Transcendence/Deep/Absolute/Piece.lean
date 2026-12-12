module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.Hcell
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Extend

/-!
Notation for cohomology of a diagram, its push to a cell, and
sending classes through the extension from good pairs.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Piece

variable {J I : Type*} [Category* J] [Category* I]
    (X : J ⥤ I) (Y : Cell J) (i : ℤ)

abbrev H (P : Iᵒᵖ ⥤ Cx) := (Y.coh (X.op ⋙ P)).H i

abbrev pin (P : Iᵒᵖ ⥤ Cx) :
    ((Y.map X).coh P).H i ≃+ H X Y i P :=
  Cx.isoH (Y.cohMapIso X P) i

section

variable {P : Iᵒᵖ ⥤ Cx} {Q : Iᵒᵖ ⥤ Cx} {R : Iᵒᵖ ⥤ Cx}

def map (f : Cx.NatX P Q) : H X Y i P →+ H X Y i Q :=
  (Y.cohNat (f.whisker _)).H i

lemma map_comp (g : Cx.NatX Q R) (f : Cx.NatX P Q) (x) :
    map X Y i (g.comp f) x = map X Y i g (map X Y i f x) := by
  change (Y.cohNat ((g.whisker X.op).comp (f.whisker X.op))).H i x = _
  rw [Cell.cohNat_comp, Cx.Hom.comp_H]
  rfl

lemma map_pin (f : Cx.NatX P Q) (x) :
    map X Y i f (pin X Y i P x) = pin X Y i Q (((Y.map X).cohNat f).H i x) :=
  Cx.Hom.H_square (Y.cohMapIso_nat X _ f).symm i x

end

section Coeff

variable {S T : Sites I} {U : Sites J}

/-- View a piece with reindexed coefficients. -/
def view (P : Coeffs S) : (P.pre X).hcell Y i ≃+ H X Y i P.Rsections :=
  AddEquiv.refl _

lemma view_hpre (P : Coeffs S) (x) :
    view X Y i P (P.hpre X Y i x) = pin X Y i P.Rsections x :=
  rfl

lemma view_map {P : Coeffs S} {Q : Coeffs T} (f : P.Arrow Q) (x) :
    view X Y i Q ((f.pre X).hcell Y i x) =
      map X Y i f.rg (view X Y i P x) := by
  obtain ⟨x,rfl⟩ := (P.hpre X Y i).surjective x
  rw [← f.hcell_pre, view_hpre, view_hpre, map_pin]
  rfl

def trayView (P : TrayCoeffs S) :
    (P.reindex X).hcell Y i ≃+ H X Y i P.cdga.cx.Rsections :=
  view X Y i P.cdga.cx

lemma trayView_hpre (P : TrayCoeffs S) (x) :
    trayView X Y i P (P.hpre X Y i x) = pin X Y i P.cdga.cx.Rsections x :=
  view_hpre ..

lemma trayView_map {P : TrayCoeffs S} {Q : TrayCoeffs T} {g : T.Map S}
    (f : TrayCoeffs.Map g P Q) (x) :
    trayView X Y i Q ((f.reindex X).hcell Y i x) =
      map X Y i f.cdga.cx.rg (trayView X Y i P x) :=
  view_map X Y i f.cdga.cx x

section

variable {K : Type*} [Category* K] {V : Sites K}
variable (F : I ⥤ K)

lemma view_over {P : Coeffs S} {Q : Coeffs V}
    (f : P.Arrow (Q.pre F)) (x) :
    view (X ⋙ F) Y i Q ((f.pre X).hcell Y i x) =
      map X Y i (Q := F.op ⋙ Q.Rsections) f.rg (view X Y i P x) :=
  view_map X Y i f x

end
end Coeff

section Ext

open Deligne
variable {K : Type} [Field K]
variable (F : J ⥤ SNC K)
variable {P : (SNC K)ᵒᵖ ⥤ Cx} {Q : (SNC K)ᵒᵖ ⥤ Cx}

abbrev cell : Cell (SchFT K) :=
  Y.map (F ⋙ SnPair.openF _)

variable (P) in
/-- Insert a piece into the extension. -/
def send : H F Y i P →+ ((cell Y F).coh (extend P)).H i :=
  (pin (F ⋙ SnPair.openF _) Y i (extend P)).symm.toAddMonoidHom.comp
    (map F Y i (Deligne.unit P))

lemma pin_send (x) :
    pin (F ⋙ SnPair.openF _) Y i (extend P) (send Y i F P x) =
      map F Y i (Deligne.unit P) x :=
  AddEquiv.apply_symm_apply ..

lemma map_openF (A : (SchFT K)ᵒᵖ ⥤ Cx) (B : (SchFT K)ᵒᵖ ⥤ Cx)
    (f : Cx.NatX A B) (x) :
    map (F ⋙ SnPair.openF _) Y i f x = map F Y i (restrictMap f) x := rfl

lemma send_nat (f : Cx.NatX P Q) (x) :
    ((cell Y F).cohNat (extendMap f)).H i (send Y i F P x) =
      send Y i F Q (map F Y i f x) := by
  apply (pin (F ⋙ SnPair.openF _) Y i (extend Q)).injective
  erw [← map_pin, pin_send, pin_send, map_openF]
  rw [← map_comp, unit_naturality, map_comp]

lemma send_pin (A : (SchFT K)ᵒᵖ ⥤ Cx) (x) :
    send Y i F (restrictBasis A) (pin (F ⋙ SnPair.openF _) Y i A x) =
      ((cell Y F).cohNat (fullUnit A)).H i x := by
  apply (pin (F ⋙ SnPair.openF _) Y i (extend (restrictBasis A))).injective
  erw [pin_send, ← map_pin, map_openF]
  rw [restrict_fullUnit]

end Ext

section

variable {K : Type*} [Category* K] (F : I ⥤ K)
    {P : Iᵒᵖ ⥤ Cx} {Q : Kᵒᵖ ⥤ Cx}

/-- A transformation induces a class on the cell `Y.map (X ⋙ F)`. -/
abbrev record (f : Cx.NatX P (F.op ⋙ Q)) :
    H X Y i P →+ ((Y.map (X ⋙ F)).coh Q).H i :=
  (Y.cohAlong (X ⋙ F) (f.whisker X.op)).H i

lemma pin_record (f : Cx.NatX P (F.op ⋙ Q)) (x) :
    pin (X ⋙ F) Y i Q (record X Y i F f x) = map X Y i f x := by
  change (Y.cohMapIso (X ⋙ F) Q).hom.H i _ = _
  erw [record, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, Cell.cohMapIso_cohAlong]
  rfl

lemma record_post {R : Kᵒᵖ ⥤ Cx} (g : Cx.NatX Q R) (f : Cx.NatX P (F.op ⋙ Q)) (x) :
    ((Y.map (X ⋙ F)).cohNat g).H i (record X Y i F f x) =
      record X Y i F ((g.whisker F.op).comp f) x := by
  rw [record, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, Cell.cohAlong_post]
  rfl

lemma record_pre {R : Iᵒᵖ ⥤ Cx} (g : Cx.NatX P (F.op ⋙ Q)) (f : Cx.NatX R P) (x) :
    record X Y i F g (map X Y i f x) = record X Y i F (g.comp f) x := by
  apply (pin (X ⋙ F) Y i Q).injective
  rw [pin_record, pin_record, map_comp]

end

open Deligne in
lemma send_record {K : Type} [Field K] (F : J ⥤ SNC K) (P : (SNC K)ᵒᵖ ⥤ Cx) (x) :
    send Y i F P x = record F Y i (SnPair.openF _) (Deligne.unit P) x := by
  apply (pin (F ⋙ SnPair.openF _) Y i (extend P)).injective
  rw [pin_send, pin_record]

end OAI.NumberTheory.Transcendence.Deep.Piece
