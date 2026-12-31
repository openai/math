module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PolishPayload
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PeakGeo
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Peak meadow is the affine chart
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


open _root_.CategoryTheory AG AG.Space Shape

variable {R : Roster} {S : Shape R}

namespace Fan

open Langlands

private abbrev pivot (S : Shape R) : WP.Pivot S.landForms := .u

/-- The U-normalized vectors form the ordinary affine space. -/
private def fill (S : Shape R) : R.unitFlat S.Rung ⟶ (pivot S).slice.space where
  app z := ⟨⟨(), pad z.2⟩, rfl⟩
  naturality φ z := by
    apply Subtype.ext
    exact congrArg (fun v => Sigma.mk () v) (pad_map φ z.2).symm

private lemma coord {A : R.Alg} (z : S.Rung → A) (j : S.Panel) (i : S.Seat j) :
    landCoord (pad z) j i = z (toRung ⟨j.1, j.2, i⟩) := by
  simp [pad]

private lemma iso_fill (S : Shape R) : IsIso (fill S) := by
  rw [Space.isIso_iff_bijective]
  intro A
  constructor
  · intro x y e
    have he : pad x.2 = pad y.2 := congrArg (fun u => (u.val.2 : S.LandVec A)) e
    refine Prod.ext rfl ?_
    funext i
    obtain ⟨⟨i,j,k⟩, rfl⟩ := bijective_toRung.surjective i
    exact (coord x.2 ⟨i, j⟩ k).symm.trans (by rw [he, coord])
  · rintro ⟨⟨⟨⟩, z⟩, hu⟩


    let e := Equiv.ofBijective _ (bijective_toRung (S := S))
    let c := fun i : S.Rung =>
      landCoord z ⟨(e.symm i).1, (e.symm i).2.1⟩ (e.symm i).2.2
    have hc : pad c = z := by
      apply land_ext (show (1 : A) = z.u from hu.symm)
      intro j i
      rw [coord]
      change c (e ⟨j.1, j.2, i⟩) = _
      unfold c
      rw [Equiv.symm_apply_apply]
    exact ⟨((), c), Subtype.ext (congrArg (fun v => Sigma.mk () v) hc)⟩

variable [WP.API] (f : Fan S)

lemma field_geo :
    OpenImm f.field ∧ Set.range (ptMap f.field) =
      (WP.boundary f.w S.landForms).nonvanishing := by
  let d := pivot S
  let c := d.chart f.w
  let i := fill S ≫ d.cover f.w
  have : IsIso i := by
    have : IsIso (d.cover f.w) := f.wp_geo.iso_u
    have := iso_fill S
    unfold i
    infer_instance
  have h : OpenImm c.ι := openImm_onSet
    ((d.sec f.w).isOpen_nonvanishing (WP.line f.w S.landForms).isLine.isBundle)
  have hc : Set.range (ptMap c.ι) = (d.sec f.w).nonvanishing := range_ptMap_onSet _
  have ed : d.sec f.w = WP.boundary f.w S.landForms := WP.Pivot.sec_u _
  rw [show f.field = i ≫ c.ι from rfl]
  refine ⟨(OpenImm.of_isIso _).comp h, ?_⟩
  have hi : Function.Surjective (ptMap i) := fun x => ⟨ptMap (inv i) x, by rw [← ptMap_comp]; simp⟩
  rw [ptMap_comp', Set.range_comp, hi.range_eq,
    Set.image_univ, hc, ed]

lemma meadow_pb :
    IsPullback f.meadow (R.meadowFlat S.Rung) f.γ f.field := by
  let i := R.meadowPerf S.Rung
  let sq := f.field_geo.1.cartesian R.p
  have t : IsPullback i (R.meadowFlat S.Rung) (perfection.proj R.p _) (𝟙 _) :=
    .of_horiz_isIso ⟨by simp; rfl⟩
  exact t.paste_horiz sq

lemma meadow_range : Set.range (ptMap f.meadow) = f.boundary.nonvanishing := by
  rw [f.meadow_pb.range_ptMap, f.field_geo.2]
  exact ((WP.boundary f.w S.landForms).nonvanishing_pull
    (WP.line f.w S.landForms).isLine.isBundle _).symm

end Fan

variable [WP.API] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [FlatCyclesAPI R.k] [ChowModelAPI R.k] [WP.WPFlatAPI R.k]

lemma Shape.peakGeoAPI : S.PeakGeoAPI where
  openImm f := f.field_geo.1.base f.meadow_pb.flip
  range f := f.meadow_range
  orientation f := by
    have sq := f.meadow_pb
    have h := f.field_geo.1.bsmooth.flat
    have m := f.payload_mold
    have e := m.be.base sq
    let U := R.unitFlat S.Rung
    rw [Ground.meadowOp, dite_eq_left e, m.op_eq]
    rw [Op.assoc _ _ _ m.flat.rep m.be.proper.rep (h.base sq.flip).rep _ _
      sq.w (Subsingleton.elim _ _)]
    have c := Op.interchange (flatOp f.field) m.be.op h.rep m.be.proper.rep sq.flip
      (show _ = _ from rfl) sq.w
    rw [flatOp_base h sq.flip, m.be.op_base sq] at c
    rw [c, ← Op.assoc _ _ _ m.flat.rep h.rep e.proper.rep
      (show _ = toPt U from rfl) (Subsingleton.elim _ _) rfl, flatOp_thenAs m.flat h]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
