module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body

/-! # From cell geometry to the armed bunker -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Filter

variable {R : Roster} {S : Shape R}

namespace Ordnance

variable {A : Ordnance S} {O : Layer S}

lemma Cell.le_rig {X Y : A.Cell O} (h : X ≤ Y) (r : Reading A.D O) :
    X.rig r ≤ Y.rig r := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a.rig _ _ (by rw [ha]; exact .refl r)⟩

lemma cellar_to_bunker {X Y : A.Cell O} {f} (hf : f ∈ (A.cellar O).moves X Y)
    (r : Reading A.D O) : f ∈ A.bunker.moves (X.rig r) (Y.rig r) := by
  obtain ⟨a,ha,rfl⟩ := hf
  change a.layer = .refl _ at ha
  exact (a.rig r r (by rw [ha]; exact .refl r)).move


namespace Body
variable (h : A.Body)
include h

lemma screen (X : A.Rig) {U : Screen A.D S} (hu : U.Valid) (le : X.screen ≤ U) :
    ∃ Y : A.Cell U.toLayer, X ≤ Y.rig U.reading := by
  obtain ⟨f⟩ := le
  obtain ⟨Y,a,ha,-⟩ := h.shift f.map X.cell f.unit hu
  exact ⟨Y,⟨a.rig _ _ (by rw [ha]; exact f.reads)⟩⟩


lemma arrow_unique [ScanAPI R] {X Y : A.Rig} (a b : X.Arrow Y) : a = b := by
  have hu : a.cell = b.cell := h.uniq (Layer.Map.ext_of_scan
    (X:=Y.screen) X.nice.layer Y.nice.layer (a.unit.trans b.unit.symm)
    (p:=X.r.scan) a.reads b.reads)
  cases a; cases b; cases hu; rfl

variable [ScanAPI R] [ScreenAPI R]

lemma filtered : A.bunker.Filtered where
  id X := ⟨.refl X, Rig.Arrow.transplant_refl⟩
  comp := by
    rintro _ _ _ _ _ ⟨b,rfl⟩ ⟨a,rfl⟩
    exact ⟨a.trans b,a.transplant_trans b⟩
  uniq := by
    rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    rw [h.arrow_unique a b]
  inhabited := by
    obtain ⟨U,hu⟩ := ScreenAPI.any A.D S
    obtain ⟨V,hv,-,he⟩ := ScreenAPI.raise hu (le_max_left _ A.floor)
    exact ⟨(h.basic ⟨hv,by rw [he]; exact le_max_right ..⟩).rig V.reading⟩
  upper (X Y : A.Rig) := by
    obtain ⟨U,hu,hx,hy⟩ := ScreenAPI.join
      (X:=X.screen) (Y:=Y.screen) X.nice.layer Y.nice.layer
    obtain ⟨P,hp⟩ := h.screen X hu hx
    obtain ⟨Q,hq⟩ := h.screen Y hu hy
    obtain ⟨Z,hpz,hqz⟩ := h.upper P Q
    exact ⟨Z.rig _, bunker_below.mpr (hp.trans (Cell.le_rig hpz _)),
      bunker_below.mpr (hq.trans (Cell.le_rig hqz _))⟩

lemma armed : A.Armed where
  high := h.high
  width X := h.width X.cell
  access X := h.access X.cell
  root := h.root
  policy := {
    toFiltered := h.filtered
    positive _ := A.positive
    day (X : A.Rig) := h.day X.cell
    transfer := by
      rintro _ _ _ ⟨a,rfl⟩
      exact h.rig_transfer a
    split (X : A.Rig) _ _ hd he := by
      obtain ⟨Y,f,hf,g⟩ := (h.policy X.cell.holds).split X.cell hd he
      exact ⟨Cell.rig Y X.r,f,cellar_to_bunker hf X.r,g⟩
    tiny (X : A.Rig) J hJ := by
      obtain ⟨Y,f,hf,g⟩ := (h.policy X.cell.holds).tiny X.cell J hJ
      exact ⟨Cell.rig Y X.r,f,cellar_to_bunker hf X.r,g⟩
    tuple (X : A.Rig) _ _ L U hu := by
      obtain ⟨Y,f,hf,g⟩ := (h.policy X.cell.holds).tuple X.cell L U hu
      exact ⟨Cell.rig Y X.r,f,cellar_to_bunker hf X.r,g⟩ }

end Body
end Ordnance

lemma BodyAPI.arm [BodyAPI R] [ScanAPI R] [ScreenAPI R] : ArmAPI R where
  armed S := (BodyAPI.body S).mono fun _ h => h.armed

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
