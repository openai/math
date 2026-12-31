module

public import OAI.NumberTheory.Langlands.Plaque
public import OAI.NumberTheory.Langlands.SilkJet
public import OAI.NumberTheory.Langlands.LatticeModifications.SilkChain
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimStrong

/-!
# Smooth models over mixed lattice space
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ}

variable [FlatBasic R.k] [SmoothModelAPI R.k] [GrassChowAPI R.k] [ChowModelAPI R.k]

lemma auxSlotSilk (j : S.Aux) :
    Silken R.p (toPt (S.auxSlot j)) ((S.profile j.1).dim j.2) := by
  have h := grass_smooth (QC.free_fin_hasRank (pt R.k) ((S.profile j.1).dim j.2 + 1)) 1
  have := h.rep (.id_horiz _)
  have := ChowModelAPI.zariski (ProjSpace (pt R.k) (S.auxIndex j))
  have g := (PerfectEquiv.proj R.p _).silken.comp h.silken
  rw [zero_add, Nat.add_sub_cancel] at g
  simp only [one_mul] at g
  exact g

variable [Grass.API] [ProjB.CellAPI] [TotalChowAPI R.k]

omit [ChowModelAPI R.k] in
lemma returnSilk (l : ℕ) {T : Space R.k} (x y : T ⟶ latSpace R.p R.k R.n R.E) :
    Silken R.p (returnLeg.base (S.profile i).word l x y)
      (jetDim R.n R.E l + wordDim (S.profile i).word) := by
  rw [← returnLeg.drop_snd]
  exact ((isoJet.silk ..).base (returnLeg.isPullback_drop ..)).comp
    ((chain.silk ..).base (pb.isPullback ..))

variable [Subsingleton R.I]

lemma roomSilk (L : SlotLevel (S.profile i).word) :
    Silken R.p (far L) (S.dim + jetDim R.n R.E L.l) := by
  let : Unique R.I := { default := i, uniq := fun _ => Subsingleton.elim .. }
  rw [S.dim_word_sum, Fintype.sum_unique, Subsingleton.elim (default : R.I) i]
  rw [← add_rotate, add_comm]
  have ha := (Silken.pi auxSlotSilk).base (center_pb S.auxSlot)
  exact (ha.base (prod.isPullback ..).flip).comp (returnSilk ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
