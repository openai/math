module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Buoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Ashore
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.MusicAct

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Mosaic Polygon Profile
variable {F : FieldOver R.toGround} {D : ℝ}
    {c : S.Center} {C : Scene S F} {t : Tag R.p F.K}

namespace Buoy
variable {r : F.ring} {x : C.Framed} (b : Buoy D r)

variable {g : Gauge R.n R.E (F.beach D)}

lemma drift (sub : Submerges c D x g) :
    Gauge.map (enter F D) (b.dock.pulse R.σ g) = c.raft D x 0 := by
  obtain ⟨f,h,i⟩ := b.frob_surge
  rw [Center.raft, Tags.Framed.latFrame_zero]
  exact (congrArg (fun m => Gauge.shiftMap R.σ m g) i.symm).trans
    ((congrArg (Gauge.shiftMap R.σ f) sub).trans
      (congrArg (fun m => Gauge.shiftMap R.σ m (x c.i).close) h))

lemma residue (sub : Submerges c D x g) :
    Gauge.laurent (Gauge.map (b.dock.special _ b.red) g) = x.pilot.badge.g c.i := by
  obtain ⟨f,h,i⟩ := b.red_surge
  exact (congrArg (fun m => Gauge.map m g) i.symm).trans
    ((congrArg (Gauge.map f) sub).trans
      (congrArg (fun m => Gauge.map m (x c.i).close) h))

lemma root (ht : ∀ j, C.tag j = t)
    (cl : Cleared c.a (F.ashore D t.α) (salt c D x))
    (sub : Submerges c D x g) (k : ℕ) :
    cl.Root (d := b.dock) k R.σ (Gauge.map (b.dock.token k).pay g) := by
  have exact_root : b.dock.pulse R.σ g * cl.tally = g := by
    apply Gauge.map_injective (f := enter F D) (Coset.sand_inj _)
    rw [map_mul, b.drift sub, salt_lang ht cl]
    exact sub.symm
  rw [Cleared.Root, ← Dock.pulse_pay, ←map_mul, exact_root]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Buoy
