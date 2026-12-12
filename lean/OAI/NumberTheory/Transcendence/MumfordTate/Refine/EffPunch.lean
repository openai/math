module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.EffCube
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Punch

/-! # Effective punctured replacement -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective.CubeEff

open Cube

@[effect] lemma singletonP :
    Can (ALL (ι : Type) [ERep ι], INPUT i : ι, getE (Cube.singletonP i)) := by
  unfold Cube.singletonP
  eff

section

variable {ι : Type} [LinearOrder ι] [Fintype ι] [ERep ι] {J : Type*} [Category* J]
  (A : Cell J) [ERep A.ι]

instance (priority := low) {C : Type*} [Category* C] (F : J × Cube ι ⥤ C) :
    ERep (Cube.punch F A).ι := by unfold Cube.punch; infer_instance

instance {R : Type} [CommRing R] (F : J × Cube ι ⥤ SchFT R) [∀ x, AGFrame (F.obj x)] :
    CellRep (Cube.punch F A) := by unfold Cube.punch; infer_instance

instance {R : Type} [CommRing R] (F : J × Cube ι ⥤ SchFT R)
    [h : ∀ x, AGFrame (F.obj x)] : CellRep (A.map (Cube.center F)) where
  frame i := h (A.X i, Cube.empty)

end

@[effect] lemma center :
    Can (EFIN ι, ECAT J, ERING R,
      EDIAG (J × Cube ι) R F,
      let _ : ∀ j, AGFrame ((Cube.center F).obj j) :=
        fun j => inferInstanceAs (AGFrame (F.obj (j, Cube.empty)))
      diagramData (Cube.center F)) := by
  eff_intro' ι J R F
  unfold diagramData
  eff_split
  · eff_intro j
    eff_change schemeData (F.obj (j, Cube.empty))
    eff
  · eff_intro _ _ f
    eff_change getE (F.map (Prod.mkHom f (𝟙 Cube.empty)))
    eff

@[effect] lemma vertex :
    Can (EFIN ι, ECAT J, ERING R,
      EDIAG (J × Cube ι) R F, INPUT j,
      let _ : ∀ i, AGFrame ((Cube.vertex F j).obj i) :=
        fun i => inferInstanceAs (AGFrame (F.obj (j, i)))
      diagramData (Cube.vertex F j)) := by
  eff_intro' ι J R F j
  unfold diagramData
  eff_split
  · eff_intro i
    eff_change schemeData (F.obj (j, i))
    eff
  · eff_intro _ _ f
    eff_change getE (F.map (Prod.mkHom (𝟙 j) f))
    eff

variable [CellAPI]

lemma punch :
    Can (AXES ι, ECAT J, EIDXCELL J A, ERING R,
      EDIAG (J × Cube ι) R F, cellData (Cube.punch F A)) := by
  eff_intro' ι J A R F +_
  eff_apply CellAPI.tensor R J (Cube ι) A (Cube.punctBase ι) F
  all_goals eff

lemma idx_punch :
    Can (AXES ι, ECAT J, EIDXCELL J A, ECAT K,
      INPUT F : J × Cube ι ⥤ K, idxCellData (Cube.punch F A)) := by
  eff_intro' ι J A K F
  eff_apply CellAPI.idxTensor J (Cube ι) K A (Cube.punctBase ι) F
  all_goals eff

section
attribute [local irreducible] cellData idxCellData
attribute [effect] punch idx_punch
end

@[effect] lemma punchAug :
    Can (AXES ι, ECAT J, EIDXCELL J A, ERING R,
      EDIAG (J × Cube ι) R F, getE (Cube.punchAug F A)) := by
  eff_intro' ι J A R F (ia,h) (j,k)
  change A.ι × Punct ι at ia
  change A.ι at j
  eff_change getE ia at h
  eff_change getE j at k
  rw [← Prod.eta ia, Cube.punchAug_f]
  eff_change getE (ZArrow.tensorZ F (ZArrow.delta A.X ia.1 j) (Cube.d ia.2.val Cube.empty))
  eff

@[effect] lemma idx_punchAug :
    Can (AXES ι, ECAT J, EIDXCELL J A, ECAT K,
      INPUT F : J × Cube ι ⥤ K, getE (Cube.punchAug F A)) := by
  eff_intro' ι J A K F (ia,h) (j,k)
  change A.ι × Punct ι at ia
  change A.ι at j
  eff_change getE ia at h
  eff_change getE j at k
  rw [← Prod.eta ia, Cube.punchAug_f]
  eff_change getE (ZArrow.tensorZ F (ZArrow.delta A.X ia.1 j) (Cube.d ia.2.val Cube.empty))
  eff

omit [CellAPI]

@[effect] lemma idx_center :
    Can (EFIN ι, ECAT J K, INPUT F : J × Cube ι ⥤ K, getE (Cube.center F)) := by
  eff_intro' ι J K F
  eff_rep
  eff_split
  · eff_intro j
    eff_change getE (F.obj (j, Cube.empty))
    eff
  · eff_intro _ _ f
    eff_change getE (F.map (Prod.mkHom f (𝟙 Cube.empty)))
    eff

@[effect] lemma idx_vertex :
    Can (EFIN ι, ECAT J K, INPUT (F : J × Cube ι ⥤ K) (j : J), getE (Cube.vertex F j)) := by
  eff_intro' ι J K F j
  eff_rep
  eff_split
  · eff_intro i
    eff_change getE (F.obj (j, i))
    eff
  · eff_intro _ _ f
    eff_change getE (F.map (Prod.mkHom (𝟙 j) f))
    eff

end OAI.NumberTheory.Transcendence.Effective.CubeEff
