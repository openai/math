module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Pack
public import OAI.NumberTheory.Langlands.AG.Op.ColumnFamily
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimStrong
import OAI.NumberTheory.Langlands.AG.QC.FreeRank

/-!
# Auxiliary monomial decomposition
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ}

open Classical

def cap (j : S.Aux) (d : Fin ((S.profile j.1).dim j.2 + 1)) : A (S.auxSlot j) :=
  A.pull (perfection.proj R.p _) (hyperplane (QC.free _ (S.auxIndex j)) ^ d.val)

variable [ChowModelAPI R.k] [ProjChowAPI R.k]

lemma perfect (j : S.Aux) :
    BEquiv (perfection.proj R.p (ProjSpace (pt R.k) (S.auxIndex j))) := by
  -- As in TrimStrong
  have h : BProper (ProjSpace (pt R.k) (S.auxIndex j)).toPt :=
    grass_proper (QC.free_fin_hasRank _ _).isBundle 1
  have := h.rep (.id_horiz _)
  have := ChowModelAPI.zariski (ProjSpace (pt R.k) (S.auxIndex j))
  exact ChowModelAPI.proj_equiv R.p _

lemma slot_columns (j : S.Aux) :
    Op.Columns (fun d => Op.capOut (cap j d) _ (S.auxOrientSlot j)) := by
  rw [S.auxOrientSlot_eq _ (perfect j)]
  exact ((projLaw (QC.free_fin_hasRank _ _)).columns.equivCap rfl (perfect j))

abbrev RayFull (S : Shape R) := ∀ j : S.Aux, Fin ((S.profile j.1).dim j.2 + 1)

variable [Subsingleton R.I]

def atSlot (S : Shape R) (i : R.I) : (S.profile i).Aux ≃ S.Aux :=
  Equiv.ofBijective (fun u => (⟨i,u⟩ : S.Aux))
    ⟨@sigma_mk_injective R.I (fun j => (S.profile j).Aux) i,
      fun ⟨j,u⟩ => by cases Subsingleton.elim i j; exact ⟨u,rfl⟩⟩

def rayEquiv (S : Shape R) (i : R.I) : Ray S i ≃ RayFull S :=
  Equiv.piCongrLeft (fun j => Fin ((S.profile j.1).dim j.2 + 1)) (atSlot S i)

omit [ChowModelAPI R.k] [ProjChowAPI R.k] in
lemma column_eq (e : Ray S i) :
    Op.caps (fun j => cap j (rayEquiv S i e j)) = S.trimPower i e.exp := by
  unfold Op.caps
  rw [← Equiv.prod_comp (atSlot S i)]
  unfold Shape.trimPower
  refine Finset.prod_congr rfl (fun j _ => ?_)
  have h : rayEquiv S i e (atSlot S i j) = e j :=
    congrFun ((rayEquiv S i).symm_apply_apply e) j
  dsimp only
  erw [h, cap, Shape.auxHp, A.pull_comp, map_pow, map_pow]
  rfl

lemma columns (S : Shape R) (i : R.I) :
    Op.Columns (fun e : Ray S i => Op.capOut (S.trimPower i e.exp) _ S.auxOrient) := by
  have h := (Op.columns_tuple slot_columns).reindex (rayEquiv S i)
  simp only [column_eq] at h
  exact h

variable [FlatAPI R.k]

lemma auxStrong (S : Shape R) (i : R.I) :
    S.auxOrient.Strong (wordDim (S.profile i).word - (S.dim : ℤ)) := by
  let : Unique R.I := { default := i, uniq := fun _ => Subsingleton.elim .. }
  rw [S.dim_word_sum, Fintype.sum_unique, Subsingleton.elim (default : R.I) i]
  simpa using S.auxStrong

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
