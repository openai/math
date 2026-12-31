module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ray
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Access
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Occlude
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Parallax
import OAI.AlgebraicGeometry.Langlands.CFF.Song.Pulse

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open AG AG.Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
    {Y : Special O} {A B C : R.Alg}


private lemma bg_mono {K : CFF.FunctionField R.k} {H : Type} [Field H] [Algebra R.k H]
    [FpqcSheaf Y.space] (φ : K.Gen ⟶ CommAlgCat.of R.k H) :
    Function.Injective (Y.space.map φ) := by
  have ff : φ.hom.toRingHom.Flat := by
    let := φ.hom.toRingHom.toAlgebra
    exact inferInstanceAs (Module.Flat K.Generic H)
  let c : FlatCover K.Gen := {
    I := Unit
    B _ := CommAlgCat.of R.k H
    f _ := φ
    flat _ := ff
    cover _ := ⟨(), ⊥, Subsingleton.elim _ _⟩
  }
  intro _ _ e
  exact FpqcSheaf.eq ⟨c,fun _ _ ψ => by dsimp only; rw [map_comp,map_comp]; exact congrArg _ e⟩

variable {K : CFF.FunctionField R.k} {T : Finset K.Places}
  {b : BG Y K T} {r : Reading D O} {s : Y.gd.Pixel} {L : EPicR s.gd}
  [FpqcSheaf Y.space]

private lemma echo (H : Type) [Field H] [Algebra R.k H] [IsAlgClosed H]
    [PerfectRing (CommAlgCat.of R.k H) R.p] (φ : K.Gen ⟶ CommAlgCat.of R.k H)
    (amp : r.PieceAmple s L)
    (moves : Sampling.Moving b) (event : (b.event r).Nonempty)
    (sel : point b.gen.pt ⊥ ∈ s.set) :
    0 < (b.song.pixel s sel).degreeR L := by
  obtain ⟨a,cover,dense⟩ := amp
  obtain ⟨j,pb⟩ := cover H (b.gen.badge.map φ)
  have inj : Function.Injective φ := φ.hom.injective
  rw [← Badge.map_smul] at pb
  have pb' := Badge.occluded _ inj pb
  let f : D.Stone → D.Stone := (MulOpposite.op j • ·)
  obtain ⟨d,h,hd⟩ := dense.inter_open_nonempty (f ⁻¹' b.event r)
    ((b.event_clopen r).isOpen.preimage (continuous_const_smul _))
    (event.preimage (MulAction.surjective _))
  obtain ⟨hm,hs⟩ := b.occlusion r s pb' sel d h
  obtain ⟨x,xg,map⟩ := (r.piece s a d).beam b j hm hs
  rw [← MarkerPiece.map_slice r s a d x b.song sel map, ← CFF.Song.degreeR_pull]
  apply x.stellar_pos hd H φ
  rintro y ⟨_,edge⟩
  let z := (r.piece s a d).root y
  have v := MarkerPiece.root_act _ edge
  rw [MarkerPiece.root_map,MarkerPiece.root_map,xg,
    show fromBase _ = fromBase _ ≫ φ from ?_,RootPt.map_comp] at v
  · obtain ⟨a,h,e⟩ := RootPt.parallax inj (bg_mono φ) v
    apply moves
    refine ⟨j⁻¹ • z,a,h,?_⟩
    rw [RootPt.act_smul] at e
    rw [RootPt.marker_map]
    exact (inv_smul_smul j _).symm.trans (congrArg _ e)
  · exact (fromBase_comp _).symm

lemma Reading.PieceAmple.echo_pos (amp : r.PieceAmple s L)
    (moves : Sampling.Moving b) (event : (b.event r).Nonempty)
    (sel : point b.gen.pt ⊥ ∈ s.set) :
    0 < (b.song.pixel s sel).degreeR L := by
  let H := AlgebraicClosure K.Generic
  exact echo H (CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k K.Generic H)) amp moves event sel

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
