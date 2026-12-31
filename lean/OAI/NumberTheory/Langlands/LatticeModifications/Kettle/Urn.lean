module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Pantry
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateAPI
public import OAI.NumberTheory.Langlands.AG.RowsAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Still

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside

/-!
Funding from hinge rates. Plain layers suffice for the central side.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall


variable {R : Roster} {S : Shape R}

open _root_.CategoryTheory
section
variable {D : Setting R} {O : Layer S} [IsIso O.spBase]

private def sample {A : R.Alg} (x : Inspector S A) : O.sp A :=
  (inv O.spBase).app ((S.forget le_top).app x.x)

private lemma sample_eq {A : R.Alg} (x : Inspector S A) :
    O.spBase.app (sample x) = (S.forget le_top).app x.x := by rw [sample,← comp_app, IsIso.inv_hom_id,id_app]

private lemma inj {A : R.Alg} : Function.Injective (O.spBase.app (A := A)) := by
  intro x y e
  simpa only [← comp_app,IsIso.hom_inv_id,id_app] using congrArg ((inv O.spBase).app) e

private def emptyRead (hne : Nonempty D.Stone) : Reading D O where
  pick x _ := sample x
  base x _ := sample_eq x
  map f x _ := by
    rw [sample,sample, ← (inv O.spBase).naturality, ← (S.forget _).naturality]
    rfl
  reframe x _ a ha := by
    apply inj
    erw [sample_eq, O.equivariant_spBase.act]
    refine Eq.trans ?_ ((S.equivariant_forget (l := ⊤) (m := O.level) le_top).action a x.x ha).symm
    congr 1
    exact sample_eq x
  shift _ _ _ := rfl
  lc _ _ := by exact isOpen_const
  surj x y e := ⟨hne.some,inj ((sample_eq x).trans e.symm)⟩
end

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
variable [S.RateAPI]

lemma pantry {D : Setting R} {O : Layer S} [IsIso O.spBase] [NeZero O.level]
    (ho : O.Valid) {ν} (hν : D.Average ν) : ∃ r : Reading D O, Pantry r ν := by
  have hu : ν 1 = 1 := hν.total
  have h : Nonempty D.Stone := by
    by_contra! he
    have : (1 : LocallyConstant D.Stone ℝ) = 0 := by ext i; exact isEmptyElim i
    rw [this,map_zero] at hu
    exact zero_ne_one hu
  exact ⟨emptyRead h, Shape.RateAPI.orchard _ ho hν.toBalanced,hν.toBalanced,hu⟩

lemma vault {A : Ordnance S} (ha : A.Forge) (X : A.Rig) [NeZero X.O.level]
    [RowsAPI R.k] {ν} (hν : A.D.Balanced ν) :
    Vault X ν ((A.belt ν).crop X) where
  valid := ha.skiff X
  store := ⟨_, Shape.RateAPI.orchard _ X.nice.layer hν, ha.minted hν X⟩
  detect d hr hn := by
    have hd := X.nice.dense
    rw [Model.generic_eq] at hd
    obtain ⟨r⟩ := X.farm.param.rows X.nice.charted X.nice.normal hd
    exact r.eff hr (fun _ => hn _)

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle
