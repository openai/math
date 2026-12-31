module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Replica
public import OAI.NumberTheory.Langlands.LatticeModifications.Locket.CameoSight

/-!
# A common wheel-point over a gear leads to a palm
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

lemma Badge.leaf_in {A : R.Alg} [PerfectRing A R.p] (c : Badge S A) (i : R.I)
    {w} (e : (S.profile i).word = w) (a : ℕ) (t l : ℕ∞) :
    (marked.piece R.p R.k R.σ w a).mem ((uBranch.result ..).app (c.leaf i e t l)) ↔
      Within a ((latSpace.ghostAc ..).act (ghostGauge.rat (c.g i))
        (latSpace.std _ _ _ _)) (latSpace.std _ _ _ _) := by
  subst w
  rw [c.leaf_result, marked.piece_mem]
  change Within _ (c.pole.1 i).val.tgt _ ↔ _
  rw [c.pole_land, (c.mark i).land_tgt]

variable [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E]
  (D : Locket R.p R.k R.σ R.n)
  {q p : Eon} {lo : q.Valid S D.a} {hi : p.Valid T D.a} {i : R.I}
  (L : lo.Stamp i D.dst D.t D.l D.s) (H : hi.Stamp i D.src D.t D.l D.s)
  {Y : Node R.k} {high : Y.Map (hi.node i Unit)}
  {f} {F : GD.Map Y.gd (S.gd q.l) f}

lemma cameo_palm
    {z} {Z : GD.Map Y.gd D.scene z}
    (ze : Z.arr ≫ D.fst.arr = (hi.grounded i high).arr ≫ H.route.arr)
    (zw : Z.arr ≫ D.snd.arr = F.arr ≫ L.route.arr) :
    ∃ P : lo.Palm hi i (fun c d => c.g i = d.g i) 0 high F,
      ∃ g : Y.Map D.cameo,
        g.map.arr ≫ D.scope.map.arr = Z.arr ∧
        g.trans D.east = high.trans H.facet ∧
        g.trans D.west = P.low.trans L.facet := by
  obtain ⟨g,gz,ge⟩ := Node.backfill D.east_strict D.scope.cart
    (D.H.tray _ _ _ _).cart (palette.pb_bank _ D.rim_pb _) D.east_arr
    (u := high.trans H.facet) (V := Z) ((H.arr high).trans ze.symm)
  have e : (g.trans D.west).map.arr ≫ L.tray.map.arr = F.arr ≫ L.route.arr :=
    (congrArg (g.map.arr ≫ ·) D.west_arr).trans ((congrArg (· ≫ D.snd.arr) gz).trans zw)
  obtain ⟨low,arr,gw⟩ := L.lift e
  have ov := GD.sameObj arr
  refine ⟨⟨low,ov,arr,?_⟩,g,gz,ge,gw.symm⟩
  intro A hA _ y c d co _ eqc
  refine ⟨L.link H low high y (by rw [ov]; exact co) ?_,fun z => ?_⟩
  · rw [gw, ← ge]
    apply D.cameo_sight (g.f.app y)
    · intro j
      have pr := GD.sameObj
        (F := (g.map.trans D.scope.map).trans D.snd)
        (F' := F.trans L.route)
        ((congrArg (· ≫ D.snd.arr) gz).trans zw)
      exact ((j • c).leaf_atlas i _ L.fits _).trans
        ((congrArg (S.voyage L.fits i L.word).app co).trans (congrArg (·.app y) pr.symm))
    · intro j
      rw [Eon.Valid.Stamp.leaf,Eon.Valid.Stamp.leaf,Badge.leaf_key,Badge.leaf_key,
        Badge.smul_g,Badge.smul_g,eqc]
    · intro j
      rw [Eon.Valid.Stamp.leaf,Eon.Valid.Stamp.leaf,Badge.leaf_in,Badge.leaf_in,
        Badge.smul_g,Badge.smul_g,eqc]
  · rw [add_zero]
    exact Badge.sector_eq eqc.symm z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
