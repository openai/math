module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.LegProof
public import OAI.NumberTheory.Langlands.AG.PanelEuler
public import OAI.NumberTheory.Langlands.AG.BK.PointBook
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.AuxWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimArena
import OAI.NumberTheory.Langlands.LatticeModifications.UpperColumn

/-! # Panel bundles in the arena -/

@[expose] public noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shutter
open AG Space Stile AuxWindow

variable {R : Roster} (S : Shape R)

abbrev restriction : S.arena ⟶ S.uArena := pb.fst ..

abbrev atSlot (i : R.I) : S.uArena ⟶ chain R.p R.k (S.profile i).word :=
  prod.fst ≫ pi.π _ i ≫ pb.fst ..

abbrev atLeg (i : R.I) (j : (S.profile i).Leg) :=
  atSlot S i ≫ chain.edge _ _ _ j

abbrev atAux (i : R.I) (j : (S.profile i).Aux) : S.uArena ⟶ P S i j :=
  prod.snd ≫ pi.π _ ⟨i,j⟩ ≫ perfection.proj ..

variable {S} (i : R.I) (j : (S.profile i).Aux)

def plain : Bund (pt R.k) :=
  ⟨W S i j,(QC.free_fin_hasRank ..).isBundle⟩

def right : Bund (P S i j) :=
  ⟨_,(Grass.hasRank_Q (W S i j) 1).isBundle⟩

def left : Bund (P S i j) :=
  ⟨_,Grass.isBundle_K 1 (plain i j).property⟩

lemma aux_add :
    BK.cl (right i j) + BK.cl (left i j) =
      BK.pull (toPt _) (BK.cl (plain i j)) := by
  rw [add_comm,BK.pull_cl]
  symm
  apply BK.seq (f:=Grass.ι (W S i j) 1) (g:=Grass.q _ _)
  exact fun _ x => ⟨Grass.injective_ι x, Grass.exact_ι_q x, Grass.surjective_q_app x⟩

variable (S)

def high (a : S.Panel) : Bund S.uArena :=
  match a.2 with
  | .inl j => (Bund.pull (atLeg S a.1 j)).obj (chain.panel.top ..)
  | .inr j => (Bund.pull (atAux S a.1 j)).obj (right a.1 j)

def low (a : S.Panel) : Bund S.uArena :=
  match a.2 with
  | .inl j => (Bund.pull (atLeg S a.1 j)).obj (chain.panel.bottom ..)
  | .inr j => (Bund.pull (atAux S a.1 j)).obj (left a.1 j)

abbrev grade (a : S.Panel) := (S.profile a.1).step a.2

lemma high_rank (a : S.Panel) :
    (high S a).obj.HasRank (grade S a).grRank := by
  rcases a with ⟨i,j|j⟩
  · exact (chain.panel.quotient_rank ..).pull (atLeg S i j)
  · exact (Grass.hasRank_Q ..).pull (atAux S i j)

lemma low_rank (a : S.Panel) :
    (low S a).obj.HasRank ((S.profile a.1).size a.2 - (grade S a).grRank) := by
  rcases a with ⟨i,j|j⟩
  · exact (chain.panel.floor_rank ..).pull (atLeg S i j)
  · exact (Grass.hasRank_K _ (QC.free_fin_hasRank ..)).pull (atAux S i j)

lemma high_card (a : S.Panel) :
    (high S a).obj.HasRank (Fintype.card {k // (grade S a).High (grade S a).factor k}) := by
  rw [← Nat.card_eq_fintype_card,Step.card_high_grRank]
  exact high_rank ..

lemma slot_src :
    ∃ f, restriction S ≫ atSlot S i ≫ chain.src .. = toPt _ ≫ f := by
  let F := latSpace.F R.p R.k R.n 1 R.σ
  refine ⟨R.standard ≫ pi.π _ i ≫ F, ?_⟩
  rw [atSlot, Category.assoc, Category.assoc, pb.condition]
  exact congrArg (fun f => f ≫ pi.π _ i ≫ F) (pb.condition S.footing R.standard)

lemma add_after (a : S.Panel) :
    BK.pull (restriction S) (BK.cl (high S a) + BK.cl (low S a)) =
      ((S.profile a.1).size a.2) • BK.cl (Bund.unit S.arena) := by
  rcases a with ⟨i,j|j⟩ <;> simp only [high,low] <;>
    rw [←BK.pull_cl, ←BK.pull_cl, ←map_add]
  · obtain ⟨f,e⟩ := slot_src S i
    rw [atLeg,BK.pull_comp,chain.edge_red,←BK.pull_comp,←BK.pull_comp,Category.assoc,e,BK.pull_comp,
      BK.pull_cl f]
    exact BK.pull_cl_pt _ ((latSpace.hasRank_red ..).pull f)
  · rw [aux_add,←BK.pull_comp,←BK.pull_comp]
    exact BK.pull_cl_pt _ (QC.free_fin_hasRank ..)

abbrev H (a : S.Panel) : Bund S.arena :=
  (Bund.pull (restriction S)).obj (high S a)

abbrev L (a : S.Panel) : Bund S.arena :=
  (Bund.pull (restriction S)).obj (low S a)

lemma euler (r : S.RankOne) (a : S.Panel) :
    PanelEuler (H S a) (L S a) (grade S a).dim := by
  have e : (grade S a).rank = 1 := by
    rcases a with ⟨i,j|j⟩
    · exact r i _ (List.get_mem ..)
    · rfl
  have hn := (grade S a).rank_le
  let n := (S.profile a.1).size a.2
  have d : (grade S a).dim = n-1 := by simp [Step.dim,e,n]
  have hi := (high_rank S a).pull (restriction S)
  have lo := (low_rank S a).pull (restriction S)
  rw [d]
  constructor
  · rw [Step.grRank,e] at hi lo
    split at hi
    · rename_i h
      rw [ite_eq_left h] at lo
      exact .inl ⟨hi,lo⟩
    · rename_i h
      rw [ite_eq_right h,Nat.sub_sub_self (by omega)] at lo
      exact .inr ⟨hi,lo⟩
  · rw [show n-1+1 = n by omega,H,L,←BK.pull_cl,←BK.pull_cl,←map_add]
    exact add_after S a

lemma high_covers (a : S.Panel) :
    Covers ((QC.pull (S.retreat 1)).obj (high S a).obj)
      (S.activePane a).high.eqc := by
  rcases a with ⟨i,j|j⟩
  · exact covers_cap i j
  · refine ⟨(EQC.pull (selectMap S i j)).obj (fixed.obj (Grass.Q (W S i j) 1)), ⟨Iso.refl _⟩,
      fun h => ?_⟩
    rw [collapse, ←through]
    exact (panes S i j h).1

lemma low_covers (a : S.Panel) :
    Covers ((QC.pull (S.retreat 1)).obj (low S a).obj)
      (S.activePane a).low.eqc := by
  rcases a with ⟨i,j|j⟩
  · exact covers_sole i j
  · refine ⟨(EQC.pull (selectMap S i j)).obj (fixed.obj (Grass.K (W S i j) 1)), ⟨Iso.refl _⟩,
      fun h => ?_⟩
    rw [collapse, ←through]
    exact (panes S i j h).2

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shutter
