module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Starlight
public import OAI.NumberTheory.Langlands.AG.Crest

/-!
# Projective law above the tile
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace Mosaic
open QC Pennon
variable (p k) (a : Mosaic w)

variable [Finite E] [Grass.API]

abbrev starGleam := (flag _).dual.pull (a.starboard p k)

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k] [FlatAPI k]
    [ProjChowAPI k] [ChartedAPI k] [ChowModelAPI k] [AmpleAPI]

lemma crest : Crest (a.lofty p k) (c1 (a.starGleam p k)) a.dim := by
  let L := flag (a.stars p k)
  let N := (flag _).pull (Pennon.push (a.shine_split p k))
  let t := asIso (classifies L (push_incl (a.shine_split p k)))
  have e : c1 L.dual = c1 N.dual :=
    c1_iso (dualIso L.bund N.bund t)
  change Crest _ (c1 (N.dual.pull (perfection.proj p _))) _
  rw [c1_pull,← e]
  exact Pennon.crest p (a.stars_rank p k)

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
