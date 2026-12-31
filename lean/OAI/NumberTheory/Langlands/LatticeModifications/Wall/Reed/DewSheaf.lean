module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed
public import OAI.NumberTheory.Langlands.AG.SheafBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RecoverWet

/-! # Sheaf property -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} (r : Reed S) {A B : R.Alg}

lemma sep [FpqcSheaf R.line] [FpqcSheaf (S.atlas r.level)] [FpqcSheaf r.Y]
    {x y : r.layer.space A}
    (h : FLocal A fun φ => r.layer.space.map φ x = r.layer.space.map φ y) :
    x = y := by
  have ht : r.layer.t.app x = r.layer.t.app y := FpqcSheaf.eq (h.mono (fun φ e => by
    rw [← r.layer.t.naturality, ← r.layer.t.naturality,e]))
  have hb : r.x.app x = r.x.app y := FpqcSheaf.eq (h.mono (fun φ e => by
    erw [← r.x.naturality, ← r.x.naturality]; exact congrArg _ e))
  apply r.eq_of_wet (Prod.ext ht hb)
  intro B φ e
  let u : r.layer.sp B := ⟨_,(r.layer.t.naturality φ x).trans e⟩
  let v : r.layer.sp B := ⟨_,(r.layer.t.naturality φ y).trans (ht ▸ e)⟩
  suffices r.openDry.app u = r.openDry.app v from congrArg Subtype.val (r.dry_injective this)
  refine FpqcSheaf.eq ((h.base φ).mono ?_)
  intro C ψ he
  rw [← r.openDry.naturality, ← r.openDry.naturality]
  rw [Space.map_comp,Space.map_comp] at he
  exact congrArg _ (Subtype.ext he)


public lemma fpqc [FpqcSheaf R.line] [FpqcSheaf (S.atlas r.level)] [FpqcSheaf r.Y] :
    FpqcSheaf r.layer.space where
  existsUnique_glue {A} U h f := by
    obtain ⟨t,ht,_⟩ := FpqcSheaf.existsUnique_glue U h (f ≫ r.t)
    obtain ⟨x,hx,_⟩ := FpqcSheaf.existsUnique_glue U h (f ≫ r.x)
    let Z {B : R.Alg} (φ : A ⟶ B) := R.line.map φ t = (0 : R.Coord B)
    have zm {B C : R.Alg} {φ : A ⟶ B} (e : Z φ) (ψ : B ⟶ C) : Z (φ ≫ ψ) :=
      (R.line.map_comp ..).trans ((congrArg _ e).trans (map_zero (AG.core.map _ ψ).hom))
    let loc {B : R.Alg} (φ : A ⟶ B) (p : U.mem φ) (e : Z φ) : r.layer.sp B :=
      ⟨_,(ht φ p).symm.trans e⟩
    have gl {B} (φ : A ⟶ B) (e : Z φ) : ∃ z : r.Y B, ∀ {C} (ψ : B ⟶ C) p,
        r.Y.map ψ z = r.openDry.app (loc _ p (zm e ψ)) := by
      let j : (U.preimage (Spec.map φ)).space ⟶ r.layer.sp := {
        app s := loc _ s.property (zm e s.val)
        naturality ψ s := Subtype.ext (f.naturality ψ ⟨φ ≫ s.val,s.property⟩)
      }
      exact (FpqcSheaf.existsUnique_glue _ (h.base φ) (j ≫ r.openDry)).exists
    choose z hz using @gl


    let a : r.Wet A := {
      t := t
      x := x
      y := z
      natural := fun φ ψ e e' =>
        FpqcSheaf.eq ((h.base (φ ≫ ψ)).mono fun η p => by
          rw [← r.Y.map_comp,hz φ e _ p,hz (φ ≫ ψ) e' η p]
          rfl)
      over := fun φ e => FpqcSheaf.eq ((h.base φ).mono fun ψ p => by
        rw [← r.base.naturality,hz φ e ψ p,← (S.atlas _).map_comp,hx _ p]
        exact r.dry_over _)
    }
    have glues {B} (φ : A ⟶ B) (p : U.mem φ) :
        r.layer.space.map φ (r.wet.symm a) = f.app ⟨φ,p⟩ := by
      change r.space.map φ _ = _
      apply r.wet.injective
      rw [r.wet_map,Equiv.apply_symm_apply]
      refine Wet.ext (ht φ p) (hx φ p) ?_
      intro C ψ e e'
      have d : Z (φ ≫ ψ) := (R.line.map_comp ..).trans e
      have k := hz _ d (𝟙 C) (U.map ψ p)
      rw [Space.map_id] at k
      refine k.trans ?_
      change (r.wet (f.app (U.space.map ψ ⟨φ,p⟩))).y (𝟙 _) _ = _
      have iv := (congrArg r.wet (f.naturality ψ ⟨φ,p⟩)).trans (r.wet_map ..)
      exact r.y_congr iv (h' := ((R.line.map_id _).trans e'))
    exact ⟨_,@glues,fun b hb =>
      r.sep (h.mono fun φ p => (hb φ p).trans (glues φ p).symm)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed
