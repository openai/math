module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CenterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimOrient
public import OAI.NumberTheory.Langlands.AG.ChowSegre
public import OAI.NumberTheory.Langlands.AG.ChowDegree
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.AG.ChowHomotopy
import OAI.NumberTheory.Langlands.AG.Op.ProjLaw.ProjEquiv
import OAI.NumberTheory.Langlands.AG.Op.FamilyIntegral
import OAI.NumberTheory.Langlands.AG.QC.FreeRank

/-!
# Auxiliary cost integrals
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] (S)

abbrev auxD (j : S.Aux) := (S.profile j.1).dim j.2

def fruit (j : S.Aux) : A (S.auxSlot j) :=
  A.pull (perfection.proj ..) (hyperplane _)

def basket (e : S.Aux → ℕ) : A S.auxiliary :=
  ∏ j, A.pull (pi.π S.auxSlot j) (fruit S j ^ e j)

open Classical in
variable (R) in
class FruitLaw : Prop where
  strong (S : Shape R) : S.auxOrient.Strong (- ∑ j, (auxD S j : ℤ))
  integral (S : Shape R) (e : S.Aux → ℕ) :
    S.auxOrient.integral (basket S e) = if e = auxD S then 1 else 0

variable [ChowModelAPI R.k] [ChernAPI R.k] [FlatAPI R.k] [ProjChowAPI R.k]
  [CycleAPI R.k] [ChowPointAPI R.k]

private lemma ripe (j : S.Aux) :
    (S.auxOrientSlot j).Strong (-(auxD S j : ℤ)) ∧ BProper (toPt (S.auxSlot j)) ∧
    ∀ i : ℕ, (S.auxOrientSlot j).integral (fruit S j ^ i) =
      if i = auxD S j then 1 else 0 := by
  let r := QC.free_fin_hasRank (pt R.k) (auxD S j + 1)
  have g : BEquiv (perfection.proj R.p (ProjSpace (pt R.k) (S.auxIndex j))) := by
    have := (grass_proper r.isBundle 1).rep (.id_horiz _)
    have := ChowModelAPI.zariski (ProjSpace (pt R.k) (S.auxIndex j))
    exact ChowModelAPI.proj_equiv _ _
  have t : (S.auxOrientSlot j).Strong (-(auxD S j : ℤ)) := by
    rw [S.auxOrientSlot_eq j g,← add_zero (-_)]
    refine Op.Strong.thenAs ?_
      ((PerfectEquiv.proj _ _).homotopy_rep g.proper.rep).toStrong _
    apply BSmooth.strong
    simpa only [one_mul,Nat.add_sub_cancel] using! grass_smooth r 1
  have p : (S.auxOrientSlot j).ProjLaw (fruit S j) (auxD S j + 1) := by
    rw [S.auxOrientSlot_eq j g]
    exact (projLaw r).comp_equiv g rfl
  have d : (fruit S j).HasDegree 1 :=
    (chern_degree (Grass.hasRank_Q ..).isBundle 1).pull _
  refine ⟨t,p.proper,fun i => ?_⟩
  split
  next h => subst i; rw [p.integral_pow (Nat.lt_succ_self _),ite_eq_left rfl]
  next h =>
    apply (pt_duality R.k).ext
    have e := (t.degree.integral (d.pow i)).eval (pt_duality R.k).degree
    rw [grade_eq_bot (fun _ => by rw [iDim_pt]; omega),Submodule.mem_bot] at e
    rw [e]
    simp [Op.eval]

lemma fruitLaw : FruitLaw R where
  strong S := by
    rw [← Finset.sum_neg_distrib]
    exact Op.Strong.tuple (fun j => (ripe S j).1)
  integral S e := by
    rw [auxOrient,basket,Op.integral_tuple _ (fun j => (ripe S j).2.1)]
    simp_rw [show ∀ j, _ from fun j => (ripe S j).2.2 (e j)]
    split
    next h => subst e; simp
    next h =>
      obtain ⟨j,hj⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
