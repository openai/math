module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Monoidal
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Cartesian
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Tate

/-!
# Base-change functor on DAgm

For a map `u : Sp l ⟶ Sp k`, `DAgm.baseChange u` is an exact
(triangulated) symmetric monoidal functor on effective geometric motives.
Compatibility with composing base changes, and Tate and Kummer objects.

Includes isomorphisms on cells `bcL`, `bcT`, `bcTateOne`,
`bcTpow`, `bcTate`. Also versions in DAgm on their Q images.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.DAgm

open CategoryTheory MonoidalCategory AlgebraicGeometry

variable {k l m : Type} [Field k] [Field l] [Field m]
  (u : Sp l ⟶ Sp k)
  (X Y : DAgm k) {A B : Cell (SmFT k)}

/-- Base change on effective geometric motives. -/
@[implicit_reducible]
def baseChange : DAgm k ⥤ DAgm l :=
  dgLift _ (admissible_baseChange u)

local notation "F" => SmFT.baseChangeFunctor u

@[simp] lemma cell_baseChange :
    ((baseChange u).obj X).cell = X.cell.map F := rfl

@[dagm_cells] lemma baseChange_obj :
    (baseChange u).obj X = (Q l).obj (X.cell.map F) := rfl

lemma baseChange_Q_obj :
    (baseChange u).obj ((Q k).obj A) = (Q l).obj (A.map F) := rfl

@[dagm_cells] lemma baseChange_Q_map (f : A ⟶ B) :
    (baseChange u).map ((Q k).map f) = (Q l).map (Cell.mapMap F f) :=
  dgLift_map _ (admissible_baseChange u) f

instance : (baseChange u).CommShift ℤ := by unfold baseChange; infer_instance
instance : (baseChange u).IsTriangulated := by
  change (dgLift _ (admissible_baseChange u)).IsTriangulated
  infer_instance

@[dagm_cells] lemma baseChange_commShift_hom (n : ℤ) :
    ((baseChange u).commShiftIso n).hom.app X = (Q l).map (X.cell.mapShiftIso F n).hom := by
  refine (dgLift_commShift_hom _ (admissible_baseChange u) n).trans ?_
  rw [Cell.mapDG_shiftIso]

@[dagm_cells] lemma baseChange_commShift_inv (n : ℤ) :
    ((baseChange u).commShiftIso n).inv.app X = (Q l).map (X.cell.mapShiftIso F n).inv := by
  refine (dgLift_commShift_inv _ (admissible_baseChange u) n).trans ?_
  rw [Cell.mapDG_shiftIso]

/-! ## Tensor structure -/

open Functor.LaxMonoidal Functor.OplaxMonoidal

instance : (baseChange u).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := (Q l).mapIso (Cell.mapUnit F)
    μIso X Y := (Q l).mapIso (Cell.mapMu F X.cell Y.cell)
    μIso_hom_natural_left f Z := by
      refine naturality (baseChange u ⋙ tensorRight ((baseChange u).obj Z))
        (tensorRight Z ⋙ baseChange u)
        (fun A => (Q l).map (Cell.mapMu F A.cell Z.cell).hom) ?_ f
      intro A B f
      simp +instances only [dagm_cells]
      exact congrArg (Q l).map (μ_natural_left (Cell.mapFunctor F) f Z.cell)
    μIso_hom_natural_right Z f := by
      refine naturality (baseChange u ⋙ tensorLeft ((baseChange u).obj Z))
        (tensorLeft Z ⋙ baseChange u)
        (fun A => (Q l).map (Cell.mapMu F Z.cell A.cell).hom) ?_ f
      intro A B f
      simp +instances only [dagm_cells]
      exact congrArg (Q l).map (μ_natural_right (Cell.mapFunctor F) Z.cell f)
    associativity X Y Z := by
      simp only [dagm_cells]
      exact congrArg (Q l).map (associativity (Cell.mapFunctor F) X.cell Y.cell Z.cell)
    left_unitality X := by
      simp only [dagm_cells]
      exact congrArg (Q l).map (left_unitality (Cell.mapFunctor F) X.cell)
    right_unitality X := by
      simp only [dagm_cells]
      exact congrArg (Q l).map (right_unitality (Cell.mapFunctor F) X.cell)
  }

@[dagm_cells] lemma baseChange_ε : ε (baseChange u) = (Q l).map (Cell.mapUnit F).hom := rfl
@[dagm_cells] lemma baseChange_η : η (baseChange u) = (Q l).map (Cell.mapUnit F).inv := rfl

@[dagm_cells] lemma baseChange_μ :
    μ (baseChange u) X Y = (Q l).map (Cell.mapMu F X.cell Y.cell).hom := rfl

@[dagm_cells] lemma baseChange_δ :
    δ (baseChange u) X Y = (Q l).map (Cell.mapMu F X.cell Y.cell).inv := rfl

instance : (baseChange u).Braided where
  braided X Y := by
    simp only [dagm_cells]
    exact congrArg (Q l).map
      (Functor.LaxBraided.braided («F» := Cell.mapFunctor F) X.cell Y.cell)

/-! ## Unit and composition isomorphisms -/

open Cell

section

/-- Comparison at identity, on cells. -/
def bcId (A : Cell (SmFT k)) :
    A.map (SmFT.baseChangeFunctor (𝟙 (Sp k))) ≅ A :=
  A.mapNatIso (SmFT.baseChangeIdIso k) ≪≫ A.mapIdIso

lemma bcId_hom :
    (bcId A).hom = A.mapTrans (SmFT.baseChangeIdIso k).hom ≫ A.mapIdIso.hom := rfl

@[reassoc] lemma bcId_naturality (f : A ⟶ B) :
    mapMap (SmFT.baseChangeFunctor (𝟙 (Sp k))) f ≫ (bcId B).hom =
      (bcId A).hom ≫ f := by
  rw [bcId_hom, mapTrans_naturality_assoc, mapIdIso_naturality,
    bcId_hom, Category.assoc]

lemma bcId_spot (i) :
    (bcId A).hom.Spot i i (FreeAbelianGroup.of ((SmFT.baseChangeIdIso k).hom.app (A.X i))) :=
  ((A.mapTrans_spot (SmFT.baseChangeIdIso k).hom i).comp (A.mapIdIso_hom_spot i)).congr
    (by simp)

def baseChangeIdIso (k : Type) [Field k] :
    baseChange (𝟙 (Sp k)) ≅ 𝟭 (DAgm k) :=
  NatIso.ofComponents (fun Z => (Q k).mapIso (bcId Z.cell)) (fun f => by
    refine naturality (baseChange _) (𝟭 _) (fun Z => (Q k).map (bcId Z.cell).hom) ?_ f
    intro A B f
    simp only [dagm_cells]
    rw [bcId_naturality])

@[dagm_cells] lemma baseChangeIdIso_hom :
    (baseChangeIdIso k).hom.app X = (Q k).map (bcId X.cell).hom := rfl

@[dagm_cells] lemma baseChangeIdIso_inv :
    (baseChangeIdIso k).inv.app X = (Q k).map (bcId X.cell).inv := rfl

variable (v : Sp m ⟶ Sp l) (w : Sp m ⟶ Sp k) (h : v ≫ u = w)

local notation "G" => SmFT.baseChangeFunctor v
local notation "H" => SmFT.baseChangeFunctor w

/-- Composition comparison on cells (u then v). -/
def bcComp (h : v ≫ u = w) (A : Cell (SmFT k)) :
    (A.map F).map G ≅ A.map H :=
  (A.mapCompIso F G).symm ≪≫ A.mapNatIso (SmFT.baseChangeCompIso u v w h)

lemma bcComp_hom :
    (bcComp u v w h A).hom =
      (A.mapCompIso F G).inv ≫ A.mapTrans (SmFT.baseChangeCompIso u v w h).hom := rfl

@[reassoc] lemma bcComp_naturality (f : A ⟶ B) :
    mapMap G (mapMap F f) ≫ (bcComp u v w h B).hom =
      (bcComp u v w h A).hom ≫ mapMap H f := by
  rw [bcComp_hom, bcComp_hom, Category.assoc, Iso.eq_inv_comp,
    ← mapCompIso_naturality_assoc, Iso.hom_inv_id_assoc, mapTrans_naturality]

lemma bcComp_spot (i) :
    (bcComp u v w h A).hom.Spot i i
      (FreeAbelianGroup.of ((SmFT.baseChangeCompIso u v w h).hom.app (A.X i))) :=
  ((A.mapCompIso_inv_spot F G i).comp
    (A.mapTrans_spot (SmFT.baseChangeCompIso u v w h).hom i)).congr (by simp)

/-- Comparison for composition (change base by u then v). -/
def baseChangeCompIso (h : v ≫ u = w) :
    baseChange u ⋙ baseChange v ≅ baseChange w :=
  NatIso.ofComponents (fun Z => (Q m).mapIso (bcComp u v w h Z.cell)) (fun f => by
    refine naturality (baseChange u ⋙ baseChange v) (baseChange w)
      (fun Z => (Q m).map (bcComp u v w h Z.cell).hom) ?_ f
    intro A B f
    simp only [dagm_cells]
    rw [bcComp_naturality])

@[dagm_cells] lemma baseChangeCompIso_hom (X : DAgm k) :
    (baseChangeCompIso u v w h).hom.app X = (Q m).map (bcComp u v w h X.cell).hom := rfl

@[dagm_cells] lemma baseChangeCompIso_inv (X : DAgm k) :
    (baseChangeCompIso u v w h).inv.app X = (Q m).map (bcComp u v w h X.cell).inv := rfl

end

/-! ## Tate cells -/

/-- Torus cell. -/
def bcTorus :
    (single (SmFT.torus k)).map F ≅ single (SmFT.torus l) :=
  mapSingleIso F _ ≪≫ singleIso (SmFT.baseChangeTorusIso u)

@[reassoc] lemma bc_torusPt (a : kˣ) :
    mapMap F (singleMap (SmFT.torusPt a)) ≫ (bcTorus u).hom =
      (mapUnit F).inv ≫
        singleMap (SmFT.torusPt (Units.map (Sp.pre u).toMonoidHom a)) := by
  have e :
      (F).map (SmFT.torusPt a) ≫ (SmFT.baseChangeTorusIso u).hom =
      (SmFT.baseChangeBaseIso u).hom ≫
        SmFT.torusPt (Units.map (Sp.pre u).toMonoidHom a) := by
    have h := SmFT.baseChange_torusPt (Sp.pre u) a
    rw [Sp.map_pre] at h
    exact h
  unfold bcTorus
  rw [Iso.trans_hom, mapSingleIso_naturality_assoc, singleIso_hom, ← singleMap_comp, e,
    singleMap_comp, ← Category.assoc]
  rfl

lemma bc_torusOne :
    (mapUnit F).inv ≫ singleMap (SmFT.torusPt 1) =
      mapMap F (singleMap (SmFT.torusPt 1)) ≫ (bcTorus u).hom := by
  rw [bc_torusPt, map_one]

def bcL : (L k).map F ≅ L l :=
  mapConeIso F _ ≪≫ coneIso _ _ (mapUnit F).symm (bcTorus u) (bc_torusOne u)

lemma bcL_hom :
    (bcL u).hom = (mapConeIso F _).hom ≫
      coneMap _ _ (mapUnit F).inv (bcTorus u).hom (bc_torusOne u) := rfl

@[reassoc] lemma bcL_inCone :
    mapMap F (inCone (singleMap (SmFT.torusPt 1))) ≫ (bcL u).hom =
      (bcTorus u).hom ≫ inCone (singleMap (SmFT.torusPt 1)) := by
  rw [bcL_hom, map_inCone_assoc, inCone_coneMap]

@[reassoc] lemma bc_kummer (a : kˣ) :
    mapMap F (kummer a) ≫ (bcL u).hom =
      (mapUnit F).inv ≫ kummer (Units.map (Sp.pre u).toMonoidHom a) := by
  rw [kummer_def, mapMap_comp, Category.assoc, bcL_inCone, bc_torusPt_assoc]
  rfl

def bcT : (T k).map F ≅ T l :=
  (L k).mapShiftIso F 1 ≪≫ Cell.shiftIso (bcL u) 1

lemma bcT_hom : (bcT u).hom =
    ((L k).mapShiftIso F 1).hom ≫ shiftMap (bcL u).hom 1 := rfl

def bcTpow : ∀ n, (Tpow k n).map F ≅ Tpow l n :=
  Nat.rec (mapUnit F).symm (fun _ e => (mapMu F _ _).symm ≪≫ (bcT u ⊗ᵢ e))

lemma bcTpow_zero : bcTpow u 0 = (mapUnit F).symm := rfl

lemma bcTpow_succ (n : ℕ) :
    bcTpow u (n+1) = (mapMu F _ _).symm ≪≫ (bcT u ⊗ᵢ bcTpow u n) := rfl

lemma bcTpow_succ_hom (n : ℕ) :
    (bcTpow u (n+1)).hom =
      (mapMu F _ _).inv ≫ ((bcT u).hom ⊗ₘ (bcTpow u n).hom) := rfl

def bcTateOne : (tateOne k).map F ≅ tateOne l :=
  (L k).mapShiftIso F (-1) ≪≫ Cell.shiftIso (bcL u) (-1)

lemma bcTateOne_hom : (bcTateOne u).hom =
    ((L k).mapShiftIso F (-1)).hom ≫ shiftMap (bcL u).hom (-1) := rfl

def bcTate : ∀ n, (tate k n).map F ≅ tate l n :=
  Nat.rec (mapUnit F).symm (fun _ e => (mapMu F _ _).symm ≪≫ (bcTateOne u ⊗ᵢ e))

lemma bcTate_zero : bcTate u 0 = (mapUnit F).symm := rfl

lemma bcTate_succ (n : ℕ) :
    bcTate u (n+1) = (mapMu F _ _).symm ≪≫ (bcTateOne u ⊗ᵢ bcTate u n) := rfl

lemma bcTate_succ_hom (n : ℕ) :
    (bcTate u (n+1)).hom =
      (mapMu F _ _).inv ≫ ((bcTateOne u).hom ⊗ₘ (bcTate u n).hom) := rfl

/-- Carry a base-change isomorphism of cells to DAgm. -/
def baseChanged {C : Cell (SmFT l)} (e : A.map F ≅ C) :
    (baseChange u).obj ((Q k).obj A) ≅ (Q l).obj C :=
  (Q l).mapIso e

@[dagm_cells] lemma baseChanged_hom {C : Cell (SmFT l)} (e : A.map F ≅ C) :
    (baseChanged u e).hom = (Q l).map e.hom := rfl

@[dagm_cells] lemma baseChanged_inv {C : Cell (SmFT l)} (e : A.map F ≅ C) :
    (baseChanged u e).inv = (Q l).map e.inv := rfl

@[reassoc] lemma baseChange_kummer (a : kˣ) :
    (baseChange u).map ((Q k).map (kummer a)) ≫ (baseChanged u (bcL u)).hom =
      η (baseChange u) ≫ (Q l).map (kummer (Units.map (Sp.pre u).toMonoidHom a)) := by
  simp only [dagm_cells]
  rw [bc_kummer]

end OAI.NumberTheory.Transcendence.DAgm
