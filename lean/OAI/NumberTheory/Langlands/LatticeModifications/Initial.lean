module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedLocal
public import OAI.NumberTheory.Langlands.LatticeModifications.PointMarkerAPI.PointLift
public import OAI.NumberTheory.Langlands.AG.BranchAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Marker.Box
public import OAI.NumberTheory.Langlands.LatticeModifications.StampKey
import OAI.NumberTheory.Langlands.LatticeModifications.Cocompact
import OAI.NumberTheory.Langlands.LatticeModifications.Ratio
import OAI.NumberTheory.Langlands.LatticeModifications.Proximity
import OAI.NumberTheory.Langlands.LatticeModifications.J.Const
import OAI.NumberTheory.Langlands.AG.Space.AlgPoint

/-! Alignment at finite precision produces local markers. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {A : CommAlgCat.{0} k}
variable {σ : Equiv.Perm E} {w : List (Step n E)} {a b s t : ℕ}

namespace uBranch

open Langlands

variable {j : J p k n σ} (h : j.Allows a b) (g : j.Stamp s t)

private def cut : piece p k σ w a s ⊤ ⟶ piece p k σ w b t ⊤ :=
  let i := bounded.translate w h.inv
  stampOver g (g := i ≫ bounded.ι ..)
    (by rw [bounded.translate_ι,Category.assoc, ← marked.translate_mul,mul_inv_cancel,
      marked.translate_one,Category.comp_id]) ≫
    pb.lift (pb.fst ..) (pb.snd _ _ ≫ i) (by rw [Category.assoc]; exact (pb.isPullback ..).w)


private lemma cut_key (d : piece p k σ w a s ⊤ A)
    {x : uBranch p k σ w ⊤ ⊤ A} (hx : shed s ⊤ x = d.val.1) :
    (key ..).app (((cut h g).app d).val.1) =
      isoJet.ofGauge t (latSpace.std p n E A) (((fullMarker ..).app x)⁻¹ * J.point A j) := by
  change isoJet.castAfter _ ((key ..).app d.val.1) _ = _
  simp only [← hx, shed_key,stampJet,isoJet.castAfter_ofGauge]

omit [Finite E] in
private lemma bound_first (d : piece p k σ w a s ⊤ A) :
    (marked.piece p k σ w a).mem ((result ..).app d.val.1) := by
  rw [d.property]
  exact d.val.2.property

omit [Finite E] in
private lemma ext_piece {x y : piece p k σ w b t ⊤ A}
    (h : x.val.1 = y.val.1) : x = y :=
  Subtype.ext (Prod.ext h (Subtype.ext
    (x.property.symm.trans ((congrArg _ h).trans y.property))))

variable {K : Type} [Field K] [Algebra k K] [IsAlgClosed K] [PerfectRing K p]
  [IsAlgClosed k] [PointMarkerAPI p k n E]

omit [Finite E] [IsAlgClosed k] [PointMarkerAPI p k n E] [IsAlgClosed K] [PerfectRing K p] in
private lemma meets (d : piece p k σ w a s ⊤ (CommAlgCat.of k K))
    {x : uBranch p k σ w ⊤ ⊤ _} (hx : shed s ⊤ x = d.val.1) :
    point ((result ..).app x) ⊥ ∈ marked.disc a :=
  ⟨point ⟨_,show (marked.piece ..).mem ((result ..).app (shed s ⊤ x))
       from hx.symm ▸ bound_first d⟩ ⊥,ptMap_point ..⟩

private lemma align (rs : MarkRange w a s ⊤) (rt : MarkRange w b t ⊤)
    (ab : a + (a+a) ≤ b) (st : t + (a+a) + (a+a) ≤ s)
    {d e : piece p k σ w a s ⊤ (CommAlgCat.of k K)}
    (m : (pieceProject ..).app d = (pieceProject ..).app e) :
    ∃ (i : J p k n σ) (h : i.Allows a b) (g : i.Stamp s t), (cut h g).app d =
      (cut (J.allows_one (by omega)) (J.stamp_one (Nat.cast_le.mpr (by omega)))).app e := by
  obtain ⟨x,hx⟩ := PointMarkerAPI.lift_full rs _ (bound_first d)
  obtain ⟨y,hy⟩ := PointMarkerAPI.lift_full rs _ (bound_first e)
  have c : (atlas ..).app y = (atlas ..).app x := by
    change (atlas ..).app d.val.1 = (atlas ..).app e.val.1 at m
    rw [←hx,←hy,←comp_app,←comp_app, lower_atlas,returnLeg.lower_refl,Category.comp_id] at m
    exact m.symm
  have := ZeroCast.algebra k K p
  obtain ⟨i,w⟩ := ratio c
  obtain ⟨i,rfl⟩ := (J.map_const_bijective k).surjective i
  have w : J.point _ i * (fullMarker ..).app y = (fullMarker ..).app x := by rw [J.point_eq]; exact w
  have q := marked.bound_overlap (meets e hy) (b := a) (j := i)
    (by rw [ptMap_point,result_ratio c i w]; exact meets d hx)
  refine ⟨i, ⟨_,q,ab⟩, ⟨_,q,by exact_mod_cast st⟩, ?_⟩
  apply ext_piece
  refine ext_of_bounded rt (bound_first _) m ?_
  erw [cut_key _ _ d hx,cut_key _ _ e hy, ← w,mul_inv_rev,inv_mul_cancel_right,map_one,mul_one]

private lemma start [MarkerAPI p k n E] [BranchAPI k] (bound : BasicBound p k σ w a)
    (rs : MarkRange w a s ⊤) (rt : MarkRange w b t ⊤)
    (ab : a + (a+a) ≤ b) (st : t + (a+a) + (a+a) ≤ s)
    (v : Spec A ⟶ uAtlas p k σ w ⊤) :
    Plant (pb.snd (pieceProject p k σ w b t ⊤) v) (ptMap v ⁻¹' uAtlas.basic p k σ w ⊤) := by
  let u := pb.isPullback (pieceProject p k σ w a s ⊤) v
  let l := pb.isPullback (pieceProject p k σ w b t ⊤) v
  rw [bound.basic_eq rs,← u.flip.range_ptMap]
  let cut' {j : J p k n σ} (h : j.Allows a b) (g : j.Stamp s t) :=
    pb.lift (f := pieceProject p k σ w b t ⊤) (g := v) (pb.fst _ v ≫ cut h g)
      (pb.snd _ _) (by rw [Category.assoc]; exact u.w)
  refine Plant.stamp ((MarkerAPI.piece_branch rt).base l)
    ((MarkerAPI.piece_branch rs).base u).finiteMap.universallyClosed
    (cut' (J.allows_one (by omega)) (J.stamp_one (Nat.cast_le.mpr (by omega)))) rfl ?_
  intro Z i j e z
  obtain ⟨K,_,_,_,_,_,x,rfl⟩ := pointAlgPerfect p z
  have m : (i.app x).val.2 = (j.app x).val.2 := congrArg (fun v => v.app x) e
  obtain ⟨c,h,g,r⟩ := align rs rt ab st ((i.app x).property.trans
    ((congrArg _ m).trans (j.app x).property.symm))
  exact ⟨_,_,_,rfl,cut' h g,rfl,Subtype.ext (Prod.ext r m)⟩

end uBranch

lemma localMarkerAPI [MarkerAPI p k n E] [BasicMarkAPI p k n E]
    [BranchAPI k] [PointMarkerAPI p k n E] [IsAlgClosed k] :
    LocalMarkerAPI p k n E where
  choose {A} _ {σ w} x := by
    obtain ⟨a,h⟩ := BasicMarkAPI.bound (p := p) (k := k) σ w
    let b := a + (a+a)
    let t := MarkRange.threshold w b
    let s := max (MarkRange.threshold w a) (t+(a+a)+(a+a))
    have r : MarkRange w b t ⊤ := MarkRange.start_iff.mpr le_top
    have q : MarkRange w a s ⊤ := MarkRange.level_iff.mpr ⟨le_max_left ..,le_top⟩
    exact Marker.choose x r (start h q r le_rfl (le_max_right ..) _)
  lift_full := Marker.lift_full

end OAI.NumberTheory.Langlands.LatticeModifications
