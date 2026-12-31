module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimOrient
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.ChowFlat
import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.ChowHomotopy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Leave

/-! # Establishing the tuple trim orientation laws -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space

namespace Shape
variable {R : Roster} (S : Shape R)

set_option backward.isDefEq.respectTransparency.types false in
lemma dim_word_sum :
    S.dim = (∑ i, wordDim (S.profile i).word) + ∑ j : S.Aux, (S.profile j.1).dim j.2 := by
  simp [dim,Profile.totalDim, Fintype.sum_sum_type,Finset.sum_add_distrib,
        wordDim_eq_sum, Aux,Fintype.sum_sigma]

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [ChowModelAPI R.k] [GrassChowAPI R.k]

omit [ChowModelAPI R.k] in
private lemma auxPanelProper (j : S.Aux) :
    BProper (ProjSpace (pt R.k) (S.auxIndex j)).toPt :=
  grass_proper (QC.free_fin_hasRank _ _).isBundle 1

private lemma auxProj (j : S.Aux) :
    BEquiv (perfection.proj R.p (ProjSpace (pt R.k) (S.auxIndex j))) := by
  have := (S.auxPanelProper j).rep (.id_horiz _)
  have := ChowModelAPI.zariski (ProjSpace (pt R.k) (S.auxIndex j))
  exact ChowModelAPI.proj_equiv R.p _

private lemma auxProper : BProper S.auxiliary.toPt :=
  (BProper.pi_map (r := fun j => (S.auxSlot j).toPt)
    (fun j => (S.auxProj j).proper.comp (S.auxPanelProper j))).base (center_pb _)

variable [FlatAPI R.k]

private lemma strong_auxSlot (j : S.Aux) :
    (S.auxOrientSlot j).Strong (-((S.profile j.1).dim j.2 : ℤ)) := by
  rw [S.auxOrientSlot_eq _ (S.auxProj j), ← add_zero (-_)]
  refine Op.Strong.thenAs ?_ ((PerfectEquiv.proj _ _).homotopy_rep
    (S.auxProj j).proper.rep).toStrong _
  apply BSmooth.strong
  simpa only [one_mul,Nat.add_sub_cancel] using!
    grass_smooth (QC.free_fin_hasRank (pt R.k) ((S.profile j.1).dim j.2 + 1)) 1

lemma auxStrong :
    S.auxOrient.Strong (∑ j : S.Aux, -((S.profile j.1).dim j.2 : ℤ)) :=
  Op.Strong.tuple S.strong_auxSlot

end Shape
open Shape

variable (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [ChowModelAPI R.k] [GrassChowAPI R.k] [FlatAPI R.k]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [JetOrientationLaws R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]


omit [FlatAPI R.k] [ChainOrientation R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [JetOrientationLaws R.p R.k R.n R.E] in
private lemma familyHall (S : Shape R) {X Y Z : R.I → Space R.k}
    {f : ∀ i, Y i ⟶ X i} {g : ∀ i, Z i ⟶ Y i} {h : ∀ i, Z i ⟶ X i}
    (α : ∀ i, Op (f i)) (β : ∀ i, Op (g i)) (γ : ∀ i, Op (h i))
    (rf : ∀ i, BRep (f i)) (rg : ∀ i, BRep (g i))
    (e : ∀ i, g i ≫ f i = h i) (d : ∀ i, (α i).thenAs (β i) (e i) = γ i) :
    let wf := prod.map_fst_pb (pi.map f) S.auxiliary
    let wg := prod.map_fst_pb (pi.map g) S.auxiliary
    let wh := prod.map_fst_pb (pi.map h) S.auxiliary
    let u := S.auxOrient.base (prod.isPullback (pi X) _).flip
    (u.thenAs ((Op.family α).base wf) rfl).thenAs ((Op.family β).base wg)
      (congrArg (fun h => S.hallMap h ≫ prod.fst) (funext e)) =
        u.thenAs ((Op.family γ).base wh) rfl := by
  intro wf wg wh u
  erw [← funext d, Op.family_thenAs _ _ rf rg, Op.thenAs_base _ _
    (BRep.pi_map rf) (BRep.pi_map rg) wf wg (r := prod.map (pi.map h) _) (congrArg S.hallMap (funext e))]
  exact Op.assoc _ _ _ (S.auxProper.rep.base (prod.isPullback _ _).flip)
    ((BRep.pi_map rf).base wf) ((BRep.pi_map rg).base wg) ..

theorem prove_trimOrientLaws : TrimOrientLaws R where
  aux S := S.auxProper
  foot S m := by
    rw [show -(S.dim : ℤ) - R.jetDimens m =
      (∑ j : S.Aux, -((S.profile j.1).dim j.2 : ℤ)) +
      ∑ i, (-(wordDim (S.profile i).word : ℤ) + -(jetDim R.n R.E m : ℤ)) by
        rw [dim_word_sum, Roster.jetDimens, Nat.cast_add, Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,
          Finset.sum_add_distrib]
        simp only [Finset.sum_neg_distrib]; omega]
    exact (S.auxStrong.base _).thenAs
      ((Op.Strong.family fun i => returnLeg.strong_orient ..).base _) _
  descend S m n h := by
    rw [Roster.jetDimens,Roster.jetDimens,Nat.cast_sum,Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    exact (Op.Strong.family fun _ => returnLeg.strong_orientLower ..).base _
  compose S m n h :=
    familyHall R S (S.retOrient m)
      (fun _ => returnLeg.orientLower _ _ _ h) (S.retOrient n)
      (fun _ => (returnLeg.strong_orient ..).rep)
      (fun _ => (returnLeg.strong_orientLower ..).rep)
      (fun _ => returnLeg.lower_base ..)
      (fun _ => returnLeg.orient_comp ..)

variable [MarkerOrientation R.p R.k R.n R.E] [MarkerIntegralAPI R.p R.k R.n R.E]

theorem prove_arenaLaws : ArenaLaws R where
  proper S :=
    (S.auxProper.base (prod.isPullback _ _).flip).comp
      (.pi_map fun _ => (chain.src_proper ..).base (pb.isPullback ..))
  strong S := by
    rw [dim_word_sum,Nat.cast_add,Nat.cast_sum,Nat.cast_sum,neg_add_rev,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    exact (S.auxStrong.base _).thenAs
      ((Op.Strong.family fun _ => (chain.orient_strong ..).base _).base _) _
  retreat S m := by
    rw [Roster.jetDimens,Nat.cast_sum,← Finset.sum_neg_distrib]
    exact (Op.Strong.family fun _ => returnLeg.strong_orientDrop ..).base _
  leave S m := homotopy_leave S m
  composite S m :=
    familyHall R S
      (fun pin => (chain.orient _ _ (S.profile pin).word).base (pb.isPullback ..))
      (fun _ => returnLeg.orientDrop ..) (S.retOrient m)
      (fun _ => (chain.src_proper ..).rep.base (pb.isPullback ..))
      (fun _ => (returnLeg.strong_orientDrop ..).rep)
      (fun _ => returnLeg.drop_snd ..) (fun _ => rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
