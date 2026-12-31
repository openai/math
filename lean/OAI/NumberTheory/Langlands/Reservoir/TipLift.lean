module

public import OAI.NumberTheory.Langlands.Reservoir.ReservoirTip
public import OAI.NumberTheory.Langlands.TriCat.Cuff
import OAI.NumberTheory.Langlands.DbCuff
import OAI.NumberTheory.Langlands.Wires.WindowPeriod
import OAI.NumberTheory.Langlands.CatExact

/-!
## Lifting a tip arrow through a cuff
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands


namespace Reservoir
open DG _root_.CategoryTheory TriCat
open scoped Ac

variable [Db.Law] {I : Type} (U : UFrame I) (P : I → Cloud) (w : Width)
  [Serre.Available.{0}] [∀ i, QLinear (P i).C] [Brew]
  {d : Width} (k : (d : ℝ) ≤ w)

lemma cuff_shorten (X) :
    Cuffed (C := (Eff U P w).triCat) (shorten U P w k X) := by
  have l : (w : ℝ) - d ≤ w := sub_le_self _ d.2.le
  obtain ⟨_,h⟩ := (U.brew P).W.pane_short le_rfl k l rfl X
  obtain ⟨_,g⟩ := (U.brew P).W.pane_short le_rfl l k (by ring) X
  exact Db.cuff_of_short (A := basin U P w) g h

lemma tip_lift {X Y} {Z : (Eff U P w).Obj}
    (f : tip U P w k X ⟶ Z) (r : full U P w Y ⟶ Z)
    (h : Cuffed (C := (Eff U P w).triCat) r) :
    ∃ u p, Cuffed (C := (Eff U P w).triCat) u ∧
      u ≫ f = fullMap U P w X Y p ≫ r := by
  let X₀ : basin U P w := (U.brew P).W.panel w X
  let Y₀ : basin U P w := (U.brew P).W.panel w Y
  have lift : ∀ (V : basin U P w) (i : Mor X₀ V) (p : Mor Y₀ V),
      p.Epic → ∃ a, a ≫ₐ p = i :=
    fun _ _ _ hp => (U.brew P).W.panel_projective w _ hp
  obtain ⟨g,e⟩ := Db.cuff_lift
    lift (shorten U P w k X ≫ f) r h
  obtain ⟨a,b,_,hden,he⟩ := U.shaft_frac P w X Y g
  let i : full U P w X ≅ full U P w X :=
    (Db.up (basin U P w)).mapIso hden.iso.cat
  refine ⟨i.hom ≫ shorten U P w k X,b,?_,?_⟩
  · exact (cuff_shorten U P w k X).of_iso i.symm (Iso.refl _) (by simp)
  rw [Category.assoc, ← e, ← Category.assoc]
  have he' : i.hom ≫ (Db.up _).map g.cat = fullMap U P w X Y b :=
    ((Db.up (basin U P w)).map_comp _ _).symm.trans
      (congrArg (fun x => (Db.up (basin U P w)).map (Mor.cat x)) he)
  rw [he']

end Reservoir
end OAI.NumberTheory.Langlands
