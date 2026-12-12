module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellAPI
import OAI.NumberTheory.Transcendence.MumfordTate.A.CellEnumProof
import OAI.NumberTheory.Transcendence.Eff.Finsets
import OAI.NumberTheory.Transcendence.Eff.Cx

/-!
# Effective operations on cells

Completes `CellAPI`: these are computations directly on the finite data.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Effective

namespace CellAPIProof

open Cell

variable [FreeAbAPI] [AGBasic]

section Aux

-- Keep the same assumptions for all operations.


omit [AGBasic] in
private lemma idxEqProof : Can (ECAT J, EIDXCELL J A B, decEqE (A ⟶ B)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ f g
  rw [Hom.ext_iff]
  eff

omit [AGBasic] in
private lemma idxCompProof : Can (ECAT J, EIDXCELL J A B D,
    INPUT (f : A ⟶ B) (g : B ⟶ D), getE (f ≫ g)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g i j
  rw [comp_f]
  eff

omit [FreeAbAPI] [AGBasic] in
private lemma idxEmptyProof : Can (ECAT J, idxCellData (empty J)) := by
  dsimp only [idxCellData, Cell.empty]
  eff

private lemma idxSingleProof : Can (ECAT J, INPUT X : J, idxCellData (single X)) := by
  dsimp only [idxCellData, Cell.single]
  eff

omit [AGBasic] in
private lemma idxShiftProof : Can (ECAT J, EIDXCELL J A, INPUT n, idxCellData (A.shift n)) := by
  dsimp only [idxCellData, Cell.shift]
  eff

omit [AGBasic] in
private lemma idxConeProof : Can (ECAT J, EIDXCELL J A B, INPUT f : A ⟶ B, idxCellData (cone f)) := by
  dsimp only [idxCellData, Cell.cone]
  eff

omit [AGBasic] in
private lemma idxTensorProof : Can (ECAT I J K, EIDXCELL I A, EIDXCELL J B,
    INPUT F : I × J ⥤ K, idxCellData (tensor F A B)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A _ _ B _ _ F
  eff_split
  · eff_change finData (A.ι × B.ι)
    eff
  eff_split
  · eff_change getE (fun i : A.ι × B.ι => F.obj (A.X i.1, B.X i.2))
    eff
  eff_split
  · eff_change getE (fun i : A.ι × B.ι => A.deg i.1 + B.deg i.2)
    eff
  · eff_change getE (fun i j : A.ι × B.ι =>
      ZArrow.tensorZ F (A.d i.1 j.1) (ZArrow.delta B.X i.2 j.2) +
        ZArrow.tensorZ F (A.parity i.1 j.1) (B.d i.2 j.2))
    unfold parity
    eff

private lemma eqProof : Can (ERING R, ECELL R A B, semiEqE (A ⟶ B)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ f g
  rw [Hom.ext_iff]
  eff

private lemma compProof : Can (ERING R, ECELL R A B D,
    INPUT (f : A ⟶ B) (g : B ⟶ D), getE (f ≫ g)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g i j
  rw [comp_f]
  eff

omit [FreeAbAPI] [AGBasic] in
private lemma emptyProof : Can (ERING R, cellData (empty (SchFT R))) := by
  dsimp only [cellData, Cell.empty]
  eff_intro _ _ _ _ _
  eff_split
  · eff
  eff_split
  · eff_intro i
    eff_abort; exact i.elim
  eff

private lemma singleProof : Can (ERING R, ESCH R X, cellData (single X)) := by
  dsimp only [cellData, Cell.single]
  eff

omit [AGBasic] in
private lemma shiftProof : Can (ERING R, ECELL R A, INPUT n, cellData (A.shift n)) := by
  dsimp only [cellData, Cell.shift]
  eff

omit [AGBasic] in
private lemma coneProof : Can (ERING R, ECELL R A B, INPUT f : A ⟶ B, cellData (cone f)) := by
  dsimp only [cellData, Cell.cone]
  eff_intro _ _ _ _ _ A _ _ B _ _ f
  eff_split
  · eff
  eff_split
  · eff_intro i
    eff_destruct! i with [i] [i]
    · eff_change schemeData (A.X i)
      eff
    · eff_change schemeData (B.X i)
      eff
  eff

omit [AGBasic] in
private lemma tensorProof : Can (ERING R, ECAT I J, EIDXCELL I A, EIDXCELL J B,
    EDIAG (I × J) R F, cellData (tensor F A B)) := by
  dsimp only [cellData, Cell.tensor, parity]
  eff

omit [FreeAbAPI] in
private lemma prodMapAux :
    Can (ERING R, ESCH R X X' Y Y',
      INPUT (f : X ⟶ X') (g : Y ⟶ Y'),
      getE ((SFT.prodFunctor _).map ((f, g) : (X, Y) ⟶ (X', Y')))) :=
  SchAPI.prodMap

private lemma prodProof : Can (ERING R, ECELL R A B, cellData (A.prodCell B)) := by
  dsimp only [cellData, Cell.prodCell, tensor, parity]
  eff [prodMapAux]

end Aux

theorem assemblyStep [CellEnum] [DiagCellEnum] : CellAPI where
  ag := inferInstance
  free := inferInstance
  cell := inferInstance
  diagram := inferInstance
  idxCells := CellEnumProof.idxCells
  idxHom := CellEnumProof.idxHom
  idxEq := idxEqProof
  idxComp := idxCompProof
  idxEmpty := idxEmptyProof
  idxSingle := idxSingleProof
  idxShift := idxShiftProof
  idxCone := idxConeProof
  idxTensor := idxTensorProof
  eq := eqProof
  comp := compProof
  empty := emptyProof
  single := singleProof
  shift := shiftProof
  cone := coneProof
  tensor := tensorProof
  prod := prodProof

end CellAPIProof
end OAI.NumberTheory.Transcendence.Effective
