module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shutter
public import OAI.NumberTheory.Langlands.AG.Op.Token
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.AG.GrassProperties

/-! # Top panel mass in the arena -/

public noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shutter
open AG Space AuxWindow

variable {R : Roster} (S : Shape R)
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

private def auxLoad (j : S.Aux) : A (S.auxSlot j) :=
  A.pull (perfection.proj ..) ((hyperplane (W S j.1 j.2)) ^ (S.profile j.1).dim j.2)

private def slotLoad (i : R.I) : A (S.arenaSlot i) :=
  A.pull (pb.fst ..) (chain.brick ..)

private def load (a : S.Panel) : A S.uArena :=
  chern (high S a).obj 1 ^ (grade S a).dim

section
variable [ProjChowAPI R.k] [ChowModelAPI R.k]

private lemma aux_token (j : S.Aux) : (S.auxOrientSlot j).Token (auxLoad S j) := by
  let π : S.auxSlot j ⟶ P S j.1 j.2 := perfection.proj ..
  have : Zariski (P S j.1 j.2) := Grass.zariski ..
  have e : BEquiv π := (PerfectEquiv.proj _ _).bequiv
  let W' := W S j.1 j.2
  have r : W'.HasRank ((S.profile j.1).dim j.2 + 1) := QC.free_fin_hasRank ..
  let x := hyperplane W' ^ (S.profile j.1).dim j.2
  have m : (flatOp (Grass.π W' 1)).Token x :=
    ⟨grass_proper r.isBundle _, ((projLaw r).integral_pow (Nat.lt_succ_self _)).trans
      (ite_eq_left rfl)⟩
  have n := m.thenAs (.equiv e) (show _ = toPt _ from rfl)
  rw [mul_one] at n
  rw [auxOrientSlot_eq _ _ e]
  exact n
end

section
variable [ChernAPI R.k]

private lemma load_slot (i : R.I) :
    ∏ j, load S ⟨i,.inl j⟩ =
      A.pull prod.fst (A.pull (pi.π S.arenaSlot i) (slotLoad S i)) := by
  rw [slotLoad,←A.pull_comp,←A.pull_comp,chain.brick,map_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [map_pow,chain.H,←A.pull_comp, ←chern_pull (chain.panel.top ..).property]
  rfl

private lemma load_aux (i : R.I) (j : (S.profile i).Aux) :
    load S ⟨i,.inr j⟩ =
      A.pull prod.snd (A.pull (pi.π S.auxSlot ⟨i,j⟩) (auxLoad S ⟨i,j⟩)) := by
  rw [auxLoad,←A.pull_comp,←A.pull_comp,map_pow,hyperplane,
      ←chern_pull (Grass.hasRank_Q ..).isBundle]
  rw [load,show (grade S ⟨i,.inr j⟩).dim = (S.profile i).dim j from
      Profile.panelDim_inr ..]
  rfl

private lemma prod_load :
    ∏ a, load S a =
      A.pull prod.snd (∏ j, A.pull (pi.π _ j) (auxLoad S j)) *
        A.pull prod.fst (∏ i, A.pull (pi.π _ i) (slotLoad S i)) := by
  rw [Fintype.prod_sigma, Fintype.prod_sigma]
  simp only [Fintype.prod_sum_type, Finset.prod_mul_distrib, load_slot, load_aux, map_prod]
  exact mul_comm ..

end

private lemma mix {k : Type} [Field k] [BM (Space k)] [Biv (Space k)]
    {X Y Z : Space k} {f : Y ⟶ X} {g : Y ×ₛ Z ⟶ X}
    {a : Op f} {b : Op Z.toPt} {x y} (m : a.Token x) (n : b.Token y)
    (e : prod.map f (𝟙 Z) ≫ prod.fst = g) :
    ((b.base (prod.isPullback X Z).flip).thenAs
      (a.base (prod.map_fst_pb _ _)) e).Token
      (A.pull prod.snd y * A.pull prod.fst x) := by
  rw [show A.pull prod.snd y =
      A.pull (prod.map f (𝟙 _)) (A.pull prod.snd y) from
        A.pull_comp (prod.map f (𝟙 Z)) prod.snd _]
  exact (n.base _).thenAs (m.base _) e

variable [ChainOrientation R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
    [chain.BrickMass R.p R.k R.n R.E] [ChernAPI R.k]
    [ProjChowAPI R.k] [ChowModelAPI R.k]

private lemma token (r : S.RankOne) : S.footingOrient.Token (∏ a, load S a) := by
  have m (i : R.I) : ((chain.orient ..).base (pb.isPullback (chain.src _ _ _) _)).Token
      (slotLoad S i) := by
    unfold slotLoad
    apply Op.Token.base
    exact ⟨chain.src_proper .., chain.brick_mass _ _ _ (r i)⟩
  rw [prod_load,footingOrient]
  rw [auxOrient]
  exact mix (Op.Token.family m) (Op.Token.tuple (aux_token S)) _

lemma mass (r : S.RankOne) :
    S.arenaOrient.Token (∏ a, chern (H S a).obj 1 ^ (grade S a).dim) := by
  have t := (token S r).base (pb.isPullback _ R.standard)
  rw [map_prod] at t
  rw [arenaOrient]
  refine (congrArg ((S.footingOrient).base (pb.isPullback _ R.standard)).Token ?_).mpr t
  refine Finset.prod_congr rfl (fun a _ => ?_)
  rw [load,map_pow, ←chern_pull (high S a).property]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shutter
