module
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirBase
public import OAI.NumberTheory.Langlands.UFrame.BasinOre
public import OAI.NumberTheory.Langlands.UFrame.ReservoirRaw

/-! Tips in year coefficients and their effective identification. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open Depths
open scoped Ac

variable {I : Type} (U : UFrame I) (P : I → Cloud) (w : Width)
  [Serre.Available.{0}] [Brew] {d e : ℝ}
  (k : d ≤ w) (l : e ≤ w)

/-- Raw stepped pane. -/
@[expose] def bottle (X : (U.brew P).N) : (pool U P w).cat :=
  ⟨fun i ↦ (P i).W.pane k (U.pass P i X),
    (fill U P w (U.tankSlot P k X)).2⟩

abbrev bottleMap (X Y) (f : U.Shaft P X Y) :
    Mor (bottle U P w k X) (bottle U P w k Y) :=
  (pool U P w).map _ _ (fun i ↦ (P i).W.paneCoeff k (f i))

abbrev drink (X) : Mor (bottle U P w le_rfl X) (bottle U P w k X) :=
  (pool U P w).map _ _ (fun i ↦ (P i).W.paneDown le_rfl k (U.pass P i X))

def bottled (X) :
    IsoA (stream U P w ((U.brew P).W.pane k X)) (bottle U P w k X) :=
  (fill U P w).iso (U.pumpSlot P k X)

theorem bottled_raw (X Y) (f : U.PaneArrows P k l X Y) :
    (stream U P w).map (U.paneRaw P k l X Y f) ≫ₐ (bottled U P w l Y).hom =
      (bottled U P w k X).hom ≫ₐ (pool U P w).map _ (bottle U P w l Y) f := by
  let F := fill U P w
  have h : F.map ((U.tank P w).map (U.tankSlot P k X) (U.tankSlot P l Y) f) =
      (pool U P w).map (bottle U P w k X) (bottle U P w l Y) f :=
    U.relay_map _ (fun i ↦ Aperture.normalize_scales (P i).C w) (U.tankSlot P k X) (U.tankSlot P l Y) f
  change F.map _ ≫ₐ F.map _ = F.map _ ≫ₐ _
  erw [← h, ← F.map_seq, ← F.map_seq, U.pumpSlot_natural]


theorem bottled_natural (X Y) (f : U.Shaft P X Y) :
    (stream U P w).map ((U.brew P).W.paneCoeff k (U.bmat P X Y f)) ≫ₐ
        (bottled U P w k Y).hom =
      (bottled U P w k X).hom ≫ₐ bottleMap U P w k X Y f := by
  erw [← U.paneRaw_bmat P k]
  exact bottled_raw ..

theorem bottled_drink (X) :
    (stream U P w).map ((U.brew P).W.paneDown le_rfl k X) ≫ₐ
        (bottled U P w k X).hom =
      (bottled U P w le_rfl X).hom ≫ₐ drink U P w k X := by
  erw [← U.paneRaw_down P le_rfl]
  exact bottled_raw ..


theorem bottle_eq (X Y) (f g : U.Shaft P X Y)
    (h : U.shaft P w X Y f = U.shaft P w X Y g) :
    bottleMap U P w le_rfl X Y f = bottleMap U P w le_rfl X Y g := by
  apply (bottled U P w le_rfl X).hom_epic.cancel.mp
  rw [← bottled_natural, ← bottled_natural]
  exact congrArg (fun a ↦ (stream U P w).map a ≫ₐ (bottled U P w le_rfl Y).hom) h

theorem bottle_iso (X Y) (f : U.Shaft P X Y) (h : (U.shaft P w X Y f).IsIso) :
    (bottleMap U P w le_rfl X Y f).IsIso := by
  let e := bottled U P w le_rfl X
  suffices (e.inv ≫ₐ e.hom ≫ₐ bottleMap U P w le_rfl X Y f).IsIso by simpa using this
  unfold e
  rw [← bottled_natural]
  exact e.inv_isIso.seq (((stream U P w).map_isIso h).seq (bottled ..).hom_isIso)

end OAI.NumberTheory.Langlands.Reservoir
