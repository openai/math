module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScan
public import OAI.NumberTheory.Langlands.AG.OpenDefs
import OAI.NumberTheory.Langlands.AG.Partition

/-! # Splitting with local sections -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} (r : Reed S) {A B : R.Alg}

/-- Insert a special choice of observation. -/
def insert : R.line ×ₛ r.Y ⟶ r.space where
  app x := r.wet.symm {
    t := x.1, x := r.base.app x.2
    y := fun φ _ => r.Y.map φ x.2
    over := fun _ _ => r.base.naturality ..
    natural := fun _ _ _ _ => (r.Y.map_comp ..).symm
  }
  naturality φ x := by
    apply r.wet.injective
    rw [wet_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Wet.ext rfl (r.base.naturality ..) (fun _ _ _ => (r.Y.map_comp ..).symm)

lemma insert_forget :
    r.insert ≫ r.layer.forget = prod.lift prod.fst (prod.snd ≫ r.base) := by
  ext A x : 2
  exact congrArg (fun u : r.Wet A => (u.t,u.x)) (r.wet.apply_symm_apply _)

lemma insert_zero (x : r.layer.sp A) :
    r.insert.app (r.layer.t.app x.1,r.openDry.app x) = x.1 := by
  apply r.wet.injective
  exact (r.wet.apply_symm_apply _).trans (Wet.ext rfl (r.dry_over _) (fun _ _ _ => r.y_dry ..))


lemma iso [ZariskiSep (S.atlas r.level)] [Zariski r.Y] :
    IsoAbove r.layer.forget (ptMap prod.fst ⁻¹' R.generic) := by
  intro A x hx
  have dry {B : R.Alg} (φ : A ⟶ B) (e : R.line.map φ x.1 = (0 : R.Coord B)) :
      PrimeSpectrum B → False := by
    intro p
    exact hx (primeMap φ p) ⟨point PUnit.unit p,by
      erw [ptMap_point,ptMap_point]
      change _ = point x.1 _
      rw [← point_map,e]; rfl⟩
  let z : r.Wet A := {
    t := x.1, x := x.2
    y := fun φ e => (nonempty_of_no_prime r.Y (dry φ e)).some
    over := fun φ e => eq_of_no_prime _ _ (dry φ e)
    natural := fun _ _ _ e => eq_of_no_prime _ _ (dry _ e)
  }
  refine ⟨r.wet.symm z,congrArg (fun u : r.Wet A => (u.t,u.x)) (r.wet.apply_symm_apply z),?_⟩
  intro y ey
  refine (r.wet.eq_symm_apply).mpr
    (Wet.ext (congrArg Prod.fst ey) (congrArg Prod.snd ey)
      (fun _ _ h => eq_of_no_prime _ _ (dry _ h)))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed
