module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Vote
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.ForcePatch
public import OAI.NumberTheory.Langlands.AG.GD.Action.ActionPull
public import OAI.NumberTheory.Langlands.AG.OpenImm.PerfectionOpenSlice

/-!
# Voting on partitions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG _root_.CategoryTheory GhostSystem.Lat
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {X Y : Space k} {G : GD X} {H : GD Y} {s : GhostSystem p G n}
  {L M N : s.Lat} {I : Type}
  {Z : I → Space k} {J : ∀ i, GD (Z i)} {f : ∀ i, Z i ⟶ X}

open Space

variable [PerfectLocal p X] [PerfectLocal p G.arr]

lemma action_perfect {g : Y ⟶ X} (P : G.Action g) [PerfectLocal p Y] :
    PerfectLocal p P.gd.arr :=
  inferInstanceAs (PerfectLocal p (pb G.src g))

include p in
lemma patch_inj (part : OpenPartition f) (P : ∀ i, G.Action (f i)) :
    Function.Injective (rollE (fun i => (P i).map)) :=
  fun _ _ e => (partition_force p part).epic_inj P (congrFun e)

lemma patch_vote [Finite I] (part : OpenPartition f) (P : ∀ i, G.Action (f i)) :
    Ballot p (fun i => (P i).map) where
  bij := by
    refine ⟨patch_inj (p := p) part P, ?_⟩
    intro a
    obtain ⟨c,hc⟩ := partition_pic part (fun i => EPic.forget _ (a i))
    obtain ⟨b,hb⟩ := (partition_force p part).epic_lift P a c hc
    exact ⟨b,funext hb⟩
  detect := by
    intro Y H _ _ g v c d h
    have part' := part.base (fun i => pb.isPullback (f i) g)
    let R (i) := (P i).pull v
    apply patch_inj (p := p) part' R
    funext i
    have := (part'.openImm i).perfectLocal p
    have := action_perfect (p := p) (R i)
    exact h i (R i).map ((P i).equivariant_pull v).map (pb.condition ..).symm rfl

section
omit [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  [PerfectLocal p X] [PerfectLocal p G.arr]

variable (v : X.Pt → I) (hs : ∀ t, v (ptMap G.src t) = v (ptMap G.tgt t))

abbrev votePatch (i : I) := X.onSet {x | v x = i}

include hs in
def patchAction (i : I) : G.Action (votePatch v i).ι where
  act a x h := ⟨G.tgt.app a, by
    intro t
    change v _ = _
    rw [← ptMap_point,← hs,ptMap_point,h]
    exact x.property t⟩
  app_act _ _ _ := rfl
  act_map φ a _ _ := Subtype.ext (G.tgt.naturality φ a)
  act_id x _ h := Subtype.ext ((G.tgt_id x).trans ((G.src_id x).symm.trans h))
  act_comp _ _ _ _ _ := Subtype.ext (G.tgt_comp ..)

lemma patch_partition (hl : IsLocallyConstant v) :
    OpenPartition (fun i => (votePatch v i).ι) where
  openImm i := openImm_onSet (hl {i})
  cover x := ⟨v x,by rw [range_ptMap_onSet]; exact rfl⟩
  uniq {i j x y} e := by
    have a := Set.mem_range_self (f := ptMap (votePatch v i).ι) x
    have b := Set.mem_range_self (f := ptMap (votePatch v j).ι) y
    rw [range_ptMap_onSet,Set.mem_ofPred] at a b
    rw [← a,e,b]

end

lemma patch_team [Finite I] (v : X.Pt → I) (hl : IsLocallyConstant v)
    (hs : ∀ t, v (ptMap G.src t) = v (ptMap G.tgt t))
    (localize : ∀ (i : I) {Y : Space k} {H : GD Y} [PerfectLocal p Y] [PerfectLocal p H.arr]
      {g : Y ⟶ X} (u : H.Map G g), (∀ t, v (ptMap g t) = i) → Team (L.pull u) (M.pull u)) :
    Team L M := by
  have h := patch_partition v hl
  apply (patch_vote h (patchAction v hs)).team
  intro i
  have := (h.openImm i).perfectLocal p
  have := action_perfect (p := p) (patchAction v hs i)
  apply localize i
  exact fun t => (range_ptMap_onSet _).le (Set.mem_range_self t)

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
