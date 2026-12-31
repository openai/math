module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Block-diagonal group maps
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rep

open Matrix

variable {ι κ R R' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [CommRing R] [CommRing R']

/-- Right index chooses a block. -/
def blocksR : (ι → GL κ R) →* GL (κ × ι) R :=
  ((blockDiagonalRingHom κ ι R).toMonoidHom.comp {
    toFun := fun g i ↦ (g i).val
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl }).toHomUnits

/-- Left index chooses a block. -/
def blocksL : (ι → GL κ R) →* GL (ι × κ) R :=
  (Units.map (Matrix.reindexRingEquiv R (Equiv.prodComm κ ι)).toRingHom.toMonoidHom).comp blocksR

lemma blocksR_apply (g : ι → GL κ R) (i j) :
    (blocksR g).val i j = if i.2 = j.2 then (g i.2).val i.1 j.1 else 0 :=
  blockDiagonal_apply ..

lemma blocksL_apply (g : ι → GL κ R) (i j) :
    (blocksL g).val i j = if i.1 = j.1 then (g i.1).val i.2 j.2 else 0 :=
  blocksR_apply g (i.2, i.1) (j.2, j.1)

lemma det_blocksR (g : ι → GL κ R) :
    (blocksR g).val.det = ∏ i, (g i).val.det :=
  det_blockDiagonal _

lemma det_blocksL (g : ι → GL κ R) :
    (blocksL g).val.det = ∏ i, (g i).val.det :=
  (det_reindex_self (Equiv.prodComm κ ι) _).trans (det_blocksR g)

local notation "mg" => GeneralLinearGroup.map

lemma map_blocksR (f : R →+* R') (g : ι → GL κ R) :
    mg f (blocksR g) = blocksR (fun i ↦ mg f (g i)) := by
  ext i j
  simp only [GeneralLinearGroup.map_apply, blocksR_apply]
  split <;> simp

lemma map_blocksL (f : R →+* R') (g : ι → GL κ R) :
    mg f (blocksL g) = blocksL (fun i ↦ mg f (g i)) := by
  ext i j
  simp only [GeneralLinearGroup.map_apply, blocksL_apply]
  split <;> simp

end OAI.NumberTheory.Langlands.LatticeModifications.Rep
