module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Punch
import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-! # The map from center to punctured cohomology -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cube
open Cell Cx

variable {J : Type} [SmallCategory J] {C : Type*} [Category* C]
    (ι : Type) [LinearOrder ι] [Fintype ι]
    (A : Cell J)

abbrev rim := punch (𝟭 (J × Cube ι)) A

variable {ι}
local notation "I" => J × Cube ι
local notation "c" => Prod.sectL J (empty (ι := ι))

def toRim (P : (I)ᵒᵖ ⥤ Cx) : A.coh ((c).op ⋙ P) ⟶ₖ (rim ι A).coh P :=
  (pull P (punchAug (𝟭 _) A)).comp (A.cohMapIso c P).inv

lemma toRim_qiso (P : (I)ᵒᵖ ⥤ Cx) (h : (pull P (punchAug (𝟭 _) A)).Qiso) :
    (toRim A P).Qiso := h.comp (iso_qiso (A.cohMapIso c P).symm)

set_option backward.isDefEq.respectTransparency false in
lemma toRim_nat {P : (I)ᵒᵖ ⥤ Cx} {Q : (I)ᵒᵖ ⥤ Cx} (f : NatX P Q) :
    ((rim ι A).cohNat f).comp (toRim A P) =
      (toRim A Q).comp (A.cohNat (f.whisker (c).op)) := by
  rw [toRim, ← Hom.comp_assoc, ← cohNat_naturality]
  rfl

variable (F : J × Cube ι ⥤ C)

def rimAug : (rim ι A).map F ⟶ A.map (c ⋙ F) :=
  mapMap F (punchAug (𝟭 _) A) ≫ (A.mapCompIso c F).inv

set_option backward.isDefEq.respectTransparency false in
lemma toRim_along {P : (I)ᵒᵖ ⥤ Cx} {Q : Cᵒᵖ ⥤ Cx}
    (f : NatX P (F.op ⋙ Q)) :
    (pull Q (rimAug A F)).comp (A.cohAlong (c ⋙ F) (f.whisker (c).op)) =
      ((rim ι A).cohAlong F f).comp (toRim A P) := by
  rw [toRim, ← Hom.comp_assoc, ← cohAlong_naturality,
    rimAug, pull_comp]
  rw [show (_ ≫ _) = Hom.comp _ _ from rfl, Hom.comp_assoc, Hom.comp_assoc]
  congr 1
  ext
  simp
  exact val_pull_mapCompIso_inv ..

universe u

lemma rimAug_qiso [PunchIso.{0,0,0,0,u}]
    (Q : Cᵒᵖ ⥤ Cx.{u}) (h : ∀ j, ((cell (vertex F j)).coh Q).Acyclic) :
    (pull Q (rimAug A F)).Qiso := by
  refine (qiso_iff_square (toRim_along A F (NatX.id (F.op ⋙ Q)))
    (iso_qiso (A.cohMapIso (c ⋙ F) Q).symm)
    (iso_qiso ((rim ι A).cohMapIso F Q).symm)).mp ?_
  exact toRim_qiso A _ fun n => PunchIso.bijective (𝟭 _) A (F.op ⋙ Q) n fun i k _ =>
    (acyclic_cell_iff (F.op ⋙ Q) (vertex (𝟭 _) (A.X i))).mpr
      ((acyclic_cell_iff Q (vertex F (A.X i))).mp (h (A.X i))) k

end OAI.NumberTheory.Transcendence.Cube
