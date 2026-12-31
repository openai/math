module

public import OAI.NumberTheory.Langlands.Reservoir
import OAI.NumberTheory.Langlands.UFrame.Fraction

/-!
# Raw arrows on brewed panes

* Operations
* Fractional representation
* Checking naturality
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac
open Filter Topology Depths Win

variable [Serre.Available.{0}] {I : Type} (U : UFrame I) (P : I → Cloud)

variable [Brew] {w d d' d'' : ℝ}
  (h : d ≤ w) (k : d' ≤ w) (l : d'' ≤ w)
  (X Y Z : (U.brew P).N)

/-- Component arrows. -/
abbrev PaneArrows :=
  ∀ i, Mor ((P i).W.pane h (U.pass P i X))
    ((P i).W.pane k (U.pass P i Y))

theorem paneRaw_aid :
    U.paneRaw P h h X X (fun _ ↦ aid _) = aid _ := by
  apply incl_faithful
  rw [paneRaw, incl_liftMap, AF.map_aid]
  exact (U.jar P).map_aid _

theorem paneRaw_seq (f : U.PaneArrows P h k X Y) (g : U.PaneArrows P k l Y Z) :
    U.paneRaw P h l X Z (fun i ↦ f i ≫ₐ g i) =
      U.paneRaw P h k X Y f ≫ₐ U.paneRaw P k l Y Z g := by
  apply incl_faithful
  erw [AF.map_seq, paneRaw, paneRaw, paneRaw, incl_liftMap, incl_liftMap, incl_liftMap,
    ← ULPlan.map_seq]
  rfl

theorem paneRaw_add (f g : U.PaneArrows P h k X Y) :
    U.paneRaw P h k X Y (fun i ↦ f i + g i) =
      U.paneRaw P h k X Y f + U.paneRaw P h k X Y g := by
  apply incl_faithful
  erw [AF.map_add, paneRaw, paneRaw, paneRaw, incl_liftMap, incl_liftMap, incl_liftMap,
    ← ULPlan.map_add]
  rfl

theorem paneRaw_bmat
    (f : ∀ i, (P i).W.Mat (U.pass P i X) (U.pass P i Y)) :
    U.paneRaw P h h X Y (fun i ↦ (P i).W.paneCoeff h (f i)) =
      (U.brew P).W.paneCoeff h (U.bmat P X Y f) := rfl

theorem paneRaw_wire (f : Mor X Y) :
    U.paneRaw P h h X Y (fun i ↦ ((P i).W.pane h).map ((U.pass P i).map f)) =
      ((U.brew P).W.pane h).map f := rfl

theorem paneRaw_down (he : d' ≤ d) :
    U.paneRaw P h (he.trans h) X X (fun i ↦ (P i).W.paneDown h he _) =
      (U.brew P).W.paneDown h he X := rfl

theorem paneRaw_frac
    (f : Mor ((U.brew P).W.pane h X) ((U.brew P).W.pane h Y)) :
    ∃ a b, (U.paneRaw P h h X X a).IsIso ∧
      U.paneRaw P h h X X a ≫ₐ f = U.paneRaw P h h X Y b := by
  obtain ⟨a, b, ha, he⟩ := U.jar_fraction_width P X Y (d := d) (incl.map f)
  exact ⟨fun i ↦ (P i).W.paneCoeff h (a i), fun i ↦ (P i).W.paneCoeff h (b i), ha, he⟩

variable {B : Ac} {F G : AF (Win (U.brew P).C w) B}

theorem natural_of_raw
    (u : ∀ X, Mor (F ((U.brew P).W.pane h X)) (G ((U.brew P).W.pane h X)))
    (e : ∀ X Y a,
      F.map (U.paneRaw P h h X Y a) ≫ₐ u Y =
        u X ≫ₐ G.map (U.paneRaw P h h X Y a))
    (f : Mor ((U.brew P).W.pane h X) ((U.brew P).W.pane h Y)) :
    F.map f ≫ₐ u Y = u X ≫ₐ G.map f := by
  obtain ⟨a, b, ha, he⟩ := U.paneRaw_frac P h X Y f
  obtain ⟨z, _, hz⟩ := F.map_isIso ha
  conv => lhs; rw [← Mor.aid_seq (F.map f), ← hz]
  rw [Mor.seq_assoc z, ← F.map_seq, he, Mor.seq_assoc, e, ← he, G.map_seq,
    ← Mor.seq_assoc (u X), ← e, Mor.seq_assoc _ (u X), ← Mor.seq_assoc z, hz, Mor.aid_seq]

abbrev panelRaw (w : ℝ) := U.paneRaw P (le_refl w) (le_refl w)

theorem extend_iso_raw [Abel B] (hF : F.RightExact) (hG : G.RightExact)
    (u : ∀ X, IsoA (F ((U.brew P).W.panel w X)) (G ((U.brew P).W.panel w X)))
    (e : ∀ X Y a,
      F.map (U.panelRaw P w X Y a) ≫ₐ (u Y).hom =
        (u X).hom ≫ₐ G.map (U.panelRaw P w X Y a)) :
    ∃ η : AI F G, ∀ X, η.app ((U.brew P).W.panel w X) = u X :=
  ((U.brew P).W.panel_covers w).extend_iso hF hG u
    (fun _ _ ↦ U.natural_of_raw P (le_refl w) _ _ (fun _ ↦ (u _).hom) e)

end OAI.NumberTheory.Langlands.UFrame
