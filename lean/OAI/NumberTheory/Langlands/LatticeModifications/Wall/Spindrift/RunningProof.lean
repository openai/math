module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Spindrift.Tack
public import OAI.NumberTheory.Langlands.AG.QPFlat
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.AffSpace.AffineTotal

import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.Projective

/-!
# The yacht runs
-/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Spindrift

open Langlands

open Langlands.AG Space Shape
attribute [local instance_reducible] Fan.yacht

section
variable {k : Type} [Field k] {W X Y Z : Space k}

lemma turn [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]
    {i : W ⟶ X} {j : Y ⟶ Z} {a : W ⟶ Y} {b : X ⟶ Z}
    (s : IsPullback i a b j) (hb : BEquiv b) (hj : OpenImm j)
    {n} (hz : BFlat (toPt Z) n) :
    ((flatOp (toPt Z)).thenAs hb.op (Subsingleton.elim .. : _ = toPt _)).thenAs (flatOp i)
      (Subsingleton.elim .. : _ = toPt _) =
    (flatOp (toPt Y)).thenAs (hb.base s).op (Subsingleton.elim ..) := by
  have h := hj.bsmooth.flat
  have e := Op.interchange (flatOp j) hb.op h.rep hb.proper.rep s.flip rfl s.w
  rw [flatOp_base h, BEquiv.op_base] at e
  rw [Op.assoc _ _ _ hz.rep hb.proper.rep (h.base s.flip).rep _ _ s.w (Subsingleton.elim ..), e,
    ← Op.assoc _ _ _ hz.rep h.rep (hb.base s).proper.rep
      ((Subsingleton.elim ..) : _ = toPt _) (Subsingleton.elim ..), flatOp_thenAs hz h]

lemma isoWide {i : X ⟶ Z} {j : X ⟶ Y} {a : Y ⟶ Z}
    (s : IsPullback j (𝟙 _) a i) (h : OpenImm i) :
    IsoAbove a (Set.range (ptMap i)) := by
  intro A z hz
  obtain ⟨x, rfl⟩ := h.exists_lift_point z hz
  refine ⟨j.app x, s.w_app x, fun y e => ?_⟩
  obtain ⟨w, rfl, hw⟩ := s.exists_app y x e
  exact congrArg j.app (show w = x from hw)

end

variable {R : Roster} {S : Shape R} (f : Fan S)

lemma perfDense {X Y : Space R.k} {i : X ⟶ Y}
    (h : OpenImm i) (d : DenseRange (ptMap i)) :
    Dense (Set.range (ptMap (i.perfection R.p))) := by
  rw [(h.cartesian R.p).range_ptMap]
  exact Dense.preimage d (PerfectEquiv.proj _ _).isHomeomorph.isOpenMap

lemma open_dock : OpenImm (dock f) := WP.openImm_offι ..

lemma open_sound : OpenImm (Helm.sound f) :=
  ((open_run f).perfection R.p).comp (.of_isIso _)

variable [WP.API] [AmpleAPI] [Grass.API] [WP.NormalAPI]
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [FlatBasic R.k] [QPFlatAPI R.k]
  [ChowModelAPI R.k] [TotalChowAPI R.k]

lemma atSwirl {X : Space R.k} (e : X ≅ (swirl S).perfection R.p) :
    f.yachtOp.thenAs (flatOp (e.hom ≫ (dock f).perfection R.p))
      (Subsingleton.elim .. : _ = toPt _) =
    (R.meadowOp _).thenAs (flatOp (e.hom ≫ Helm.sound f)) (Subsingleton.elim ..) := by
  let sp := e.hom ≫ perfection.proj R.p (swirl S)
  have s : IsPullback (e.hom ≫ (dock f).perfection R.p) sp (perfection.proj _ _) (dock f) := by
    apply ((open_dock f).cartesian R.p).of_iso e.symm (.refl _) (.refl _) (.refl _) <;>
      simp [sp]
  have t : IsPullback (e.hom ≫ Helm.sound f) sp (R.meadowFlat _) (run f) := by
    apply ((open_run f).cartesian R.p).of_iso e.symm (asIso (R.meadowPerf _)).symm
      (.refl _) (.refl _) <;> simp [sp, Helm.sound, Ground.meadowFlat]
  obtain ⟨hh, n, hn⟩ := hullGood f
  have := hh.qp
  have a := (PerfectEquiv.proj R.p (Hull f)).bequiv
  have h : BFlat (toPt (Hull f)) n := (QPFlatAPI.flat_pt _ _).mpr ⟨this, hn⟩
  have : IsScheme (xy S) := (affSpacePt_isAffine _).scheme
  have b : BEquiv (R.meadowFlat S.Rung) :=
    (BEquiv.iso _).comp (PerfectEquiv.proj R.p (xy S)).bequiv

  have g : BFlat (toPt (xy S)) (Nat.card S.Rung) := (AffSpace.bsmooth _ S.Rung).flat
  have hy : f.yachtOp = (flatOp (toPt (Hull f))).thenAs a.op (Subsingleton.elim ..) :=
    polishOp_eq _ _ _
  rw [hy, Ground.meadowOp, dite_eq_left b]
  exact (turn s a (open_dock f) h).trans (turn t b (open_run f) g).symm

variable [ChartedAPI R.k]

theorem law : RunningAPI S where
  exists_running pos f := by
    obtain ⟨h⟩ := exists_helm f
    obtain ⟨j, V, d, nz⟩ := exists_tack f h
    refine ⟨j, V, ?_, Set.range (ptMap (Helm.sound f)), ?_⟩
    · rw [d]
      exact .comp (.of_isIso _) (((steer_proj f).pqpProper R.p).comp (.of_isIso _))
    let U := Set.range (ptMap (Helm.sound f))
    have s : IsPullback h.shore (𝟙 _) j.delta (Helm.sound f) := d.symm ▸ h.sq
    have op := open_sound f
    have a : OpenImm (j.above U).ι := openImm_onSet (op.isOpen.preimage (continuous_ptMap _))
    obtain ⟨e, t⟩ := changeChart a (op.base s.flip)
      ((range_ptMap_onSet _).trans s.range_ptMap.symm)
    have x : (j.above U).ι ≫ f.yachtOpen.ι = e.hom ≫ (dock f).perfection R.p := by
      rw [← t, Category.assoc, h.shore_ι]
    have z : (j.above U).ι ≫ j.delta = e.hom ≫ Helm.sound f := by
      rw [← t, Category.assoc, s.w, Category.id_comp]
    refine ⟨op.isOpen, denseComp (perfDense (open_run f) (dense_run f pos)) (denseIso _),
      isoWide s op, ?_, ?_, ?_⟩
    · exact fun i => s.range_ptMap.ge.trans (nz i)
    · change Dense (Set.range (ptMap ((j.above U).ι ≫ f.yachtOpen.ι)))
      rw [x]
      exact denseComp (denseIso _) (perfDense (open_dock f) (dense_dock f))
    · rw [x, z]
      exact atSwirl f e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Spindrift
