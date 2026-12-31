module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Gyre
public import OAI.NumberTheory.Langlands.AG.QC.Line.Seal
import OAI.NumberTheory.Langlands.AG.Space.AlgPoint

/-!
# Stamp and lowering the sail
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace Mosaic
open QC Pennon

variable [Finite E] [Grass.API]

variable (p k) (a : Mosaic w)

abbrev gyreSail := (flag (a.sextant p k)).pull (a.headingOut p k)

variable {p k} in
lemma sail_sheet (x : a.gyre p k A) :
    (a.heading p k).eval ((a.passage p k).app x) ∈ ((a.headingOut p k).app x).2.sub := by
  have := a.gyre_local p k
  obtain ⟨u,e⟩ := (a.aligned p k).detect (a.headingOut p k)
    (PerfectLocal.reduced p) (fun t => (a.gyre_sound p k t).1) x
  exact e ▸ u.2

def puff : (a.gyreSail p k).sheaf.Sec where
  eval x := ⟨_,a.sail_sheet x⟩
  naturality φ h := Subtype.ext (((a.heading p k).pull (a.passage p k)).naturality φ h)

def galeStamp : QIdeal.Stamp (a.gyre p k) := (a.gyreSail p k).toSeal (a.puff p k)

lemma gale_zeroSet :
    (a.galeStamp p k).sec.zeroSet =
      ptMap (a.passage p k) ⁻¹' Set.range (ptMap (a.tileChain p k)) := by
  refine ((a.puff p k).zeroSet_iso (bidualIso (a.gyreSail p k).bund)).trans ?_
  rw [a.tile_zeroSet p k]
  ext x
  obtain ⟨_,_,_,_,_,_,y,rfl⟩ := pointAlgPerfect p x
  rw [Set.mem_preimage,ptMap_point,Sec.zeroSet_field,Sec.zeroSet_field]
  exact Subtype.ext_iff

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
