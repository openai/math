module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.Tongs
import OAI.NumberTheory.Langlands.AG.SpaceResidue
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Refinement reaches full special venue -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke

open Langlands

open Langlands.AG _root_.CategoryTheory Space
variable {R : Roster} {S : Shape R} {O P Q : Layer S}

variable {T U : Trait S} {X : Model O T} {Y : Model P U}
open Set Function

lemma valid_special [ChartedAPI R.k] (hO : Charted O.sp)
    (h : X.Valid) : X.special.Valid :=
  ⟨h.layer,h.charted.pb hO h.layer.charted .., h.proper.base (pb.isPullback ..)⟩

lemma gen_subset (f : P.Map O) : ptMap f.map ⁻¹' O.generic ⊆ P.generic := by
  have e : f.map ≫ O.t = P.t ≫ R.ram f.e := by ext; exact f.t _
  have z : R.origin ≫ R.ram f.e = R.origin := by ext; exact (R.ram_zero_iff ..).2 rfl
  intro p hp h
  obtain ⟨q,hq⟩ := h
  refine hp ⟨q,?_⟩
  rw [← ptMap_comp, e, ptMap_comp, ← hq, ← ptMap_comp, z]

lemma range_of_iso {E F : Space R.k} {g : E ⟶ F} {s}
    (h : IsoAbove g s) : s ⊆ range (ptMap g) := by
  intro x
  induction x using Space.Pt.inductionField with
  | point k y =>
    intro hy
    obtain ⟨z,rfl⟩ := (h y (fun p => by rwa [Subsingleton.elim p ⊥])).exists
    exact ⟨point z ⊥,rfl⟩


def drop (X : Model O T) (f : P.Map O) :
    (venue f X.special).space ⟶ pb X.map f.map :=
  pb.lift ((proj f X.special).map ≫ X.spIncl) ((venue f X.special).map ≫ P.spIncl) (by
    rw [Category.assoc, show X.spIncl ≫ X.map = X.special.map ≫ O.spIncl from pb.condition ..,
      ← Category.assoc, (proj f X.special).over]
    rfl)

lemma drop_square (X : Model O T) (f : P.Map O) :
    IsPullback (drop X f) (venue f X.special).map (pb.snd ..) P.spIncl :=
  .of_right
    ((show IsPullback (proj f X.special).map (venue f X.special).map X.special.map f.sp from
      pb.isPullback ..).paste_horiz
        (show IsPullback X.spIncl X.special.map X.map O.spIncl from pb.isPullback ..))
    rfl (pb.isPullback ..)

variable (a : Y.Map X)

def visit : Y.space ⟶ pb X.map a.layer.map := pb.lift _ _ a.over

lemma visit_square :
    IsPullback Y.spIncl (enter a.special).map (visit a) (drop X a.layer) :=
  .of_bot (by exact pb.isPullback Y.map P.spIncl) ((pb.isPullback ..).hom_ext
    (by exact a.comm.symm) (by exact pb.condition Y.map P.spIncl)) (drop_square ..)


lemma tour [ChartedAPI R.k] (hX : X.Valid) (hY : Y.Valid)
    (broad : IsOpenMap (ptMap (pb.fst X.map a.layer.map))) :
    Surjective (ptMap (enter a.special).map) := by
  rw [← range_eq_univ, (visit_square a).flip.range_ptMap]
  suffices range (ptMap (visit a)) = univ by rw [this, preimage_univ]
  have s := pb.isPullback X.map a.layer.map
  have r := range_of_iso (IsoAbove.of_comp (f := visit a)
    (by exact hY.iso.mono (gen_subset _)) (hX.iso.base s))
  have d : Dense (range (ptMap (visit a))) := by
    refine (hX.dense.preimage broad).mono (subset_trans ?_ r)
    intro p hp
    change ptMap a.layer.map (ptMap (pb.snd ..) p) ∈ O.generic
    rwa [← s.pt_comm]
  have ch := hX.charted.pb hY.layer.charted hX.layer.charted X.map a.layer.map
  exact (factor_proper (i := visit a) hY.charted ch hY.layer.charted (hX.proper.base s)
    hY.proper rfl).universallyClosed.isClosed_range.closure_eq.symm.trans d.closure_eq

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke
