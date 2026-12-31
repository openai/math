module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Pan
public import OAI.NumberTheory.Langlands.MixedProof
import OAI.NumberTheory.Langlands.AG.GD.Action.Join

/-!
# Pan law
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

private def idlePull {k : Type} [Field k] {X W : Space k} {G H : GD X}
    (d : GD.Map G H (𝟙 _)) {f : W ⟶ X} (P : H.Action f) : G.Action f where
  act a y h := P.act (d.arr.app a) y ((d.src a).trans h)
  app_act a _ _ := (P.app_act ..).trans (d.tgt a)
  act_map φ a y h := (P.act_congr (d.arr.naturality ..) rfl).trans (P.act_map ..)
  act_id x y h := (P.act_congr (d.map_id x) rfl).trans (P.act_id _ _ (by simpa using h))
  act_comp a b y e h := (P.act_congr (d.comp a b e) rfl).trans (P.act_comp ..)

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ}

variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E]
variable (L : SlotLevel (S.profile i).word)
  [BranchExcisionAPI R.k] [CycleAPI R.k] [Good (pt R.k)]
  [RatBoundAPI R.k] [ChowPointAPI R.k] [OpDetectAPI R.k] [Panorama R.p R.k R.n R.E]

theorem pan (hs : Speaks L) : Pan L := by
  intro W f P hb D N hi t h
  have f' : Framed (f ≫ far L) (depth L) := by
    refine ⟨hb.bproper.rep.comp hs.room.rep, ?_, fun l => ?_⟩
    · have h := RelBound.precomp hs.room.rep hs.room.rel (hb.rel_zero hb.bproper.rep)
      simpa [depth, sub_eq_add_neg, add_comm] using h
    refine ⟨max l L.s, le_max_left .., ⟨?_⟩⟩
    have e : (L.s : ℕ∞) ≤ ((max l L.s : ℕ) : ℕ∞) := by exact_mod_cast le_max_right ..
    exact idlePull (isoJet.lowerMap e)
      ((uAtlas.action R.p R.k R.σ L.room).join ((roomAct L).join P))
  obtain ⟨hg, hr⟩ := f'.reading D hi h
  refine ⟨hg, ?_⟩
  intro _ _ b d j hj
  have H : (roomOrient L).Strong (-(depth L : ℤ)) := by
    simpa [depth, sub_eq_add_neg, add_comm] using hs.room
  rw [show D.m + ↑(depth L) - j = D.m - (-depth L+j) by ring]
  refine (hr d (-depth L+j) (by omega)).comp
    (f := fun z => (roomOrient L).thenAs z rfl) ?_
  have hm := H.bijective hb.bproper.rep rfl
  refine ⟨fun z hz => H.degree.thenAs hz rfl,hm.injective.injOn, ?_⟩
  intro y hy
  obtain ⟨z,rfl⟩ := hm.surjective y
  refine ⟨z, ?_, rfl⟩
  change ((roomOrient L).thenAs z rfl).HasDegree _ at hy
  simpa using H.reflect_degree hb.bproper.rep hy

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
