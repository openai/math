module
public import OAI.NumberTheory.RankCircuits.Lantern.Rays
public import OAI.NumberTheory.RankCircuits.Lantern.Weld

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Igneous Ramp Leaf

set_option synthInstance.maxSize 4096

namespace Igneous
variable {E : EC.Env}

@[simp] lemma tile_satActor (t : Tile) (r : Registry E) (d w) :
    ifst (satActor t r d w) = t := by standardize; rfl

@[simp] lemma row_satActor (t : Tile) (r : Registry E) (d w) :
    ifst (isnd (satActor t r d w)) = r := by standardize; rfl

end Igneous

namespace Archive
variable (z : Archive) [z.Printer] [z.Ukulele] [z.Weld]

/-- Weld plus RMS stability along permuted rows. -/
lemma near_perm (f : HPerm (Actor z.E)) (x y : z.Cast)
    (h : ∀ t r d, z.Hum (fun w => y (f (satActor t r d w))) (fun w => x (satActor t r d w))) :
    (z.permActor f (z.enact x)).Near pressS (z.enact y) := by
  have p : (z.enact (z.shuffleCast f⁻¹ y)).Near pressS (z.enact x) := by
    apply z.near_enact
    simpa using h
  rw [← Weld.perm,z.permActor_inv] at p
  simpa using p.symm.iso (z.permActor f)

end Archive
end OAI.NumberTheory.RankCircuits
