module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Amplitude
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG.BGSong
public import OAI.AlgebraicGeometry.Langlands.CFF.Song.SongPixel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
    {Y : Special O} {A B C : R.Alg}


lemma RootPt.marker_map (x : RootPt Y A) (j : R.JAll) (φ : A ⟶ B) :
    (j • x).map φ = j • x.map φ :=
  RootPt.ext (Badge.map_smul ..) rfl

namespace MarkerPiece

open AlgebraicGeometry.Langlands

variable {K : CFF.FunctionField R.k} {T : Finset K.Places}

lemma actor_id (p : MarkerPiece Y D) (x : p.space A) :
    p.actor (p.gd.id.app x) = 1 := by
  unfold actor
  rw [p.forgetGD.map_id]
  rfl

lemma beam (p : MarkerPiece Y D) (b : BG Y K T) (j : R.JAll)
    (main : p.Mem (j • b.main)) (sat : ∀ w, p.Mem (j • b.sat w)) :
    ∃ x : CFF.Song K p.gd, p.root x.gen = j • b.gen ∧ x.map p.mapGD = b.song := by
  let q := p.of _ main
  let g := p.space.map (K.regGen T) q
  let l w := p.of _ (sat w)
  have qr : p.root q = _ := p.root_of _ main
  have lr w : p.root (l w) = _ := p.root_of _ (sat w)
  have gr : p.root g = j • b.gen := by
    rw [root_map,qr,RootPt.marker_map]; rfl
  have edge w := p.exists_edge (x := g) (y := p.space.map (K.locGen w) (l w)) (b.fits w)
    (by rw [gr, root_map, lr, RootPt.marker_map, RootPt.act_smul]; exact congrArg _ (b.compat w))
  choose a e seam using edge
  let x : CFF.Song K p.gd := {
    gen := g
    loc := l
    arrow := a
    edge := e
    spread := by
      refine ⟨T,T.finite_toSet,q,rfl,fun w hw => ⟨p.injective_root ?_,p.arrow_ext ?_ ?_⟩⟩
      · rw [root_map,qr,RootPt.marker_map,lr,b.off w hw]
      · exact (e w).1.trans (p.gd.edge_id g).1.symm
      · rw [actor_id,seam,b.seam_off w hw]
  }
  have gen : p.map.app g = b.song.gen := by
    rw [p.map_app,gr]
    rfl
  refine ⟨x,gr,CFF.Song.ext gen (funext fun w => ?_) (funext fun w => ?_)⟩
  · change p.map.app (l w) = _
    rw [map_app,lr]
    rfl
  · have t := (e w).push p.mapGD
    change p.mapGD.arr.app (a w) = _
    apply Reframe.Arrow.ext (t.1.trans gen)
    rw [actor_mapGD,seam]; rfl


lemma map_slice (r : Reading D O) (s : Y.gd.Pixel) (a d) (x : CFF.Song K (r.piece s a d).gd)
    (y : CFF.Song K Y.gd) (hy : point y.gen ⊥ ∈ s.set)
    (h : x.map (MarkerPiece.mapGD _) = y) :
    x.map (r.sliceMap s a d) = y.pixel s hy := by
  subst y
  refine CFF.Song.ext rfl rfl (funext fun w => ?_)
  have u := (x.map (r.sliceMap s a d)).edge w
  have v := ((x.map (MarkerPiece.mapGD _)).pixel s hy).edge w
  exact GD.Restrict.Arrow.ext (u.src.trans v.src.symm) (u.tgt.trans v.tgt.symm) rfl

end MarkerPiece
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
