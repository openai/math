module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Stove
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.CloudReady.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.FuelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ActualClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Rig.Stock
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Stove closure -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure
open AG Space Wall PressureRoots
open scoped AG.Concrete LatticeModifications.Concrete

variable {R : Roster} {S : Shape R} {A : Ordnance S}

theorem castlist (f : A.Forge) {ν} (v : A.D.Balanced ν) (X : A.Rig) :
    Castlist X ((A.belt ν).crop X) := by
  have m := f.minted v X
  have h := m.fertile.closed.pt
  choose p e q using m.top
  refine ⟨p, fun i => ⟨e i, (generic_iff_top ..).mpr (q i)⟩, fun x hx => ?_, fun I => ?_⟩
  · obtain ⟨i, hi, u⟩ := m.covers x ((generic_iff_top ..).mp hx)
    exact ⟨i, h.injective ((e i).trans (Eq.symm hi)), fun j hj => u j
      ((congrArg _ (Eq.symm hj)).trans (e j))⟩
  · refine Set.ext fun x => exists_congr fun i => and_congr_right fun _ =>
      Iff.trans ?_ h.isInducing.specializes_iff
    exact Iff.of_eq (congrArg (· ⤳ ptMap X.farm.spIncl x) (e i).symm)

theorem zoned_cloud (X : A.Rig) {L} (r : A.CloudReady L) (w : A.D.Cloud) :
    Zoned (X.upstairs w) (L.crop X) := by
  obtain ⟨ν, b, e⟩ := r.crops w
  rw [← e X]
  exact zoned (r.armed w) (r.forge w) b.toBalanced _

theorem stove_belt (g : A.Armed) (b : A.Body) (f : A.Forge)
    (h : A.D.plaques.Windy) {ν} (v : A.D.Balanced ν) (X : A.Rig) :
    Stove X ((A.belt ν).crop X) := by
  have l := fuelLaw g X
  refine ⟨g, b, h, l, zoned g f v X, castlist f v X, ?_⟩
  rintro s L ⟨rat, p⟩
  refine ⟨rat, fun B => ?_⟩
  rcases p B with k | ⟨rfl, k⟩
  · exact (actualLaw S).passes (fewDays S) h l.temperate s.closed s.stable k
  · exact Ordnance.Rig.passes_full g rat k.generated

/-- At any windy enlargement (exists by CloudReady). -/
theorem stove {L} (r : A.CloudReady L) {w : A.D.Cloud} (h : w.plaques.Windy) :
    (∀ X : A.Rig, Stove (X.upstairs w) (L.crop X)) ∧
    ∃ ν, w.setting.Average ν ∧
      (∀ X : A.Rig, ((A.upstairs w).belt ν).crop (X.upstairs w) = L.crop X) ∧
      ∀ Y, Stove Y (((A.upstairs w).belt ν).crop Y) := by
  obtain ⟨ν, b, e⟩ := r.crops w
  have p := stove_belt (r.armed w) (r.body w) (r.forge w) h b.toBalanced
  refine ⟨fun X => ?_, ν, b, e, p⟩
  rw [← e X]
  exact p _

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
