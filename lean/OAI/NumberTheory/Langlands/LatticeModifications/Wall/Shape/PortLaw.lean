module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Slipway

/-!
# Port geometry interface
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) [RoadAPI S]

/-- Branching and level change properties. -/
class PortLaw : Prop where
  shore {Y : Space R.k} {f : Y ⟶ S.poles} {a t : ℕ} {m : ℕ∞}
      (r : S.PortRange a t m) (hf : S.WithinCores f a) (b : Branch hf.lift) :
      Branch (S.shore t m f)
  ship {Y : Space R.k} {f : Y ⟶ S.poles} {a t : ℕ} {m : ℕ∞}
      (r : S.PortRange a t m) (hf : S.WithinCores f a) (b : Branch hf.lift) :
      Branch (pb.snd (S.shore t m f) (S.seat m))
  lease {Y : Space R.k} {f : Y ⟶ S.poles} {a t : ℕ} {m l : ℕ∞}
      (r : S.PortRange a t m) (hf : S.WithinCores f a) (b : Branch hf.lift) (h : S.Fits m l) :
      Branch (pb.snd (S.shore t m f) (S.run h))
  refine {Y : Space R.k} {f : Y ⟶ S.poles} {a t t' : ℕ} {m l : ℕ∞}
      (r : S.PortRange a t m) (r' : S.PortRange a t' m) (hf : S.WithinCores f a)
      (h : S.Fits m l) (ht : (t : ℕ∞) ≤ t') :
      let g := S.lowerLease h h ht le_rfl le_rfl f
      FiniteMap g ∧ Etale g ∧ Function.Surjective (ptMap g)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
