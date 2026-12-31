module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SectorTurn
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.StampTip
public import OAI.NumberTheory.Langlands.LatticeModifications.SpinTurn

/-!
# Palette low leg in the rotated case
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor

open Set _root_.CategoryTheory AG Space Mint uBranch SlotLevel

variable {R : Roster} [ReelBase R]
  [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E]
  {S : Shape R} {a : ℕ} {q : Eon}
  {p : Eon} {b : ℕ} {r : S.Rotor}
  {lo : q.Valid r.dst a} {hi : p.Valid S b} {i : R.I} {u v : List (Step R.n R.E)}
  {t t' l l' s s' : ℕ}
  (L : lo.Stamp i (v.map (Step.map R.σ) ++ u) t l s)
  (H : hi.Stamp i (u++v) t' l' s')
  (h : (r.wheel i).Ahead u v)
  {Y : Node R.k} {high : Y.Map (hi.node i Unit)}
  {f} {F : GD.Map Y.gd (r.dst.gd q.l) f}

variable [SageRotor R]

include h in
lemma lowTip
    (ea : v.length + a ≤ b)
    (et : (t : ℕ∞) ≤ t') (el : uAtlas.Room v l l')
    (es : uAtlas.Room v s s')
    (hv : (turnTransfer R.p R.k R.σ L.level H.level ea et el es).span.Valid)
    (hp : r.Payload (hi.grounded i high) F) :
    ∃ P : lo.Palm hi i (fun c d => r.Halo c d)
          (-(v.map Step.charge).sum) high F,
      ((high.trans H.facet).trans (Transfer.ferry hv)).Agrees (P.low.trans L.facet) := by
  obtain ⟨α,k⟩ := (SageRotor.nimble hp).turn h H.fits L.fits H.throttle L.throttle el es
  let post := (high.trans H.facet).trans (Transfer.ferry hv)
  let rot := uAtlas.rotateMap R.p R.k R.σ el H.level.room L.level.room es
  have carr : post.map.arr ≫ L.tray.map.arr =
      ((hi.grounded i high).arr ≫ H.route.arr) ≫ rot.arr :=
    (congrArg ((high.trans H.facet).map.arr ≫ ·) (Transfer.ferry_arr hv)).trans
      (congrArg (· ≫ rot.arr) (H.arr high))
  obtain ⟨low,arr,eLow,spin⟩ := L.tip α (u := post) carr
  have over := GD.sameObj (F := lo.grounded i low) arr
  refine ⟨⟨low,over,arr,?_⟩,eLow⟩
  intro A hA hF z c d co dover halo
  refine ⟨L.link H low high z (by rw [over]; exact co) ?_, sector_turn h halo⟩
  obtain ⟨hs,w⟩ := spin z
  obtain ⟨M,m⟩ := k z dover halo
  rw [w]
  have tgt (j : R.JAll) :
      (L.level.world R.p R.k R.σ).tgt.app (α.obj.app z) =
        (uBranch.atlas ..).app (L.leaf (j • c)) :=
    (α.edge z).tgt.trans ((congrArg (r.dst.voyage L.fits i L.word).app co.symm).trans
      ((j • c).leaf_atlas i _ L.fits _).symm)
  refine Transfer.spin_sight _ hF _ tgt ?_ hv ((high.trans H.facet).f.app z) hs
  intro j
  refine turn_spin _ _ _ _ _ ?_ (tgt j) ?_
    (i := (j • d).motor i) (j := (j • c).motor i)
    ((j • d).leaf_key ..) ((j • c).leaf_key ..) (M := M) ?_
  · refine (α.edge z).src.trans (congrArg (uAtlas.rotate R.p R.k R.σ u v el).app ?_)
    exact (congrArg (S.voyage H.fits i H.word).app dover.symm).trans
      ((j • d).leaf_atlas i _ H.fits _).symm
  · exact (congrArg (marked.rotate R.p R.k R.σ u v).app ((j • d).leaf_result ..)).trans
      ((pole_turn halo h j).trans ((j • c).leaf_result ..).symm)
  · rw [Badge.motor_ratio]
    exact m

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
